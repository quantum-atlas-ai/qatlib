/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SpectralFilter.PhaseReadout.FourierRecoveryDefs
public import Qatlib.Concepts.DyadicOverlap.OverlapContract.DyadicMpsOverlapDefs
public import Qatlib.Concepts.DyadicOverlap.ArithLedger.DyadicMpsOverlapDefs
public import Qatlib.Concepts.DyadicOverlap.ArithLedger.DyadicMpsOverlapProgram
public import Qatlib.Concepts.DyadicOverlap.OverlapContract.DyadicMpsOverlap
public import Mathlib.Data.List.OfFn

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.DyadicOverlap.ArithLedger
open Qatlib.Concepts.DyadicOverlap.ArithLedger.DyadicMpsOverlapProgram
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.DyadicOverlap.OverlapContract
open Qatlib.Concepts.DyadicProgram.DyadicContract
open Qatlib.Concepts.SpectralFilter.PhaseReadout.ArithLedger

/-!
# Strict regression — the dyadic MPS overlap arithmetic-event program

This file is a **strict consumer** of the logged endpoint
`Qatlib.DyadicMpsOverlapProgram.g3_endpoint`, in the independent namespace
`QatlibTests.InfrastructureDyadicMpsOverlapRegression`, directly consuming the
actual constructions of `Qatlib.Concepts.DyadicOverlap.ArithLedger.DyadicMpsOverlapDefs`
and `…DyadicMpsOverlapProgram`.

The original spec of the logged endpoint: for the same transfer construction and row
contraction, generate a genuine integer-arithmetic event log; prove that the output
agrees with the plain program `overlapProgram`, give an explicit uniform polynomial
bound on the total number of arithmetic events, and give a uniform magnitude and
bit-width envelope for all intermediate integers; this covers conjugate negation, the
empty chain, and zero physical dimension, and does not equate the arithmetic count
with TM bit-time.

The frozen `g3Statement` uses the floor `Nat.log 2`; at `n = 7, d = 6, Da = Db = 6,
w = 0` with every input entry `(1, -1)` it gives the transfer entry `(12, 0)` and the
row value `12 · 432⁶ > 2⁵⁶`, so the frozen counterexample `g3Statement_false` holds.
The corrected package replaces the envelope with the ceiling `Nat.clog 2`, yielding
the corrected `widthBoundNext` / `magnitudeBoundNext`; the old contract and its
counterexample are kept as-is.

What this file actually verifies:

* **Nontrivial input + repeated values + negative imaginary parts**: the actual
  transfer entries, actual transfer matrices, and actual program output (computed by
  the program itself, not supplied externally) of the `(1, -1)` family of tensors at
  the frozen counterexample parameters;
* **The old envelope fails, the new envelope holds**: on the same family of inputs
  the measured row value strictly exceeds the old `magnitudeBound` but falls within
  the corrected `magnitudeBoundNext` — this is precisely the substance of the
  correction;
* **Measured cost**: the arithmetic-event counts of transfer construction and row
  contraction fall within the uniform polynomial envelope (actual counts delivered by
  the endpoint, not a free-form `cost` field);
* **Output events**: the event log is well-formed event by event, and the traced
  output recovers the plain `overlapProgram` value; the bit widths of the recorded
  intermediate integers fall within `widthBoundNext + 1`;
* **Partial sums**: measured values and envelopes for the transfer partial sums and
  the row partial sums;
* **Conjugate negation**: the conjugate-negation events inside transfer entries are
  genuinely recorded;
* **Degenerate branches**: the empty chain, zero physical dimension, zero input,
  orthogonal pairs, and the unnormalized Bell consumer.
-/

set_option autoImplicit false
noncomputable section

namespace QatlibTests.InfrastructureDyadicMpsOverlapRegression

open Matrix
open scoped BigOperators
open Qatlib.Concepts.DyadicProgram.DyadicContract (GI add mul run scalar dot row initial)

/-! ## A. Counterexample-family tensors: every entry is `(1, -1)` (with repeated values and negative imaginary parts) -/

/-- Frozen counterexample-family tensor (first layer): seven sites, physical
dimension `6`, bond dimension `6`, every entry `(1, -1)`. -/
def cA : Fin 7 → Fin 6 → Matrix (Fin 6) (Fin 6) GI := fun _ _ _ _ => ((1, -1) : GI)

/-- Frozen counterexample-family tensor (second layer). -/
def cB : Fin 7 → Fin 6 → Matrix (Fin 6) (Fin 6) GI := fun _ _ _ _ => ((1, -1) : GI)

/-- The constant transfer matrix on the composite bond dimension `36`: every entry `(12, 0)`. -/
def T36 : Matrix (Fin 36) (Fin 36) GI := fun _ _ => ((12, 0) : GI)

/-- The counterexample-family inputs satisfy the magnitude hypothesis for `w = 0` (first layer). -/
theorem cA_hA : ∀ (i : Fin 7) (s : Fin 6) (a a' : Fin 6),
    (cA i s a a').1.natAbs ≤ 2 ^ 0 ∧ (cA i s a a').2.natAbs ≤ 2 ^ 0 := by
  intro i s a a'
  show (1 : ℤ).natAbs ≤ 2 ^ 0 ∧ (-1 : ℤ).natAbs ≤ 2 ^ 0
  decide

/-- The counterexample-family inputs satisfy the magnitude hypothesis for `w = 0` (second layer). -/
theorem cB_hB : ∀ (i : Fin 7) (s : Fin 6) (b b' : Fin 6),
    (cB i s b b').1.natAbs ≤ 2 ^ 0 ∧ (cB i s b b').2.natAbs ≤ 2 ^ 0 := by
  intro i s b b'
  show (1 : ℤ).natAbs ≤ 2 ^ 0 ∧ (-1 : ℤ).natAbs ≤ 2 ^ 0
  decide

/-! ## B. Measured transfer entries and transfer matrices (conjugate negation) -/

/-- Conjugate negation indeed flips the sign of the imaginary part. -/
theorem conjGI_negates_imag : conjGI ((1, -1) : GI) = (1, 1) := rfl

/-- Measured transfer entry: each of the six physical terms contributes `(2, 0)`,
for a total of `(12, 0)`.

The free indices are eliminated by `show` (the transfer terms are independent of the
indices), so `decide` applies. -/
theorem transferEntry_concrete : ∀ (j : Fin 7) (a a' b b' : Fin 6),
    transferEntry (cA j) (cB j) a a' b b' = ((12, 0) : GI) := by
  intro j a a' b b'
  show (List.ofFn fun _ : Fin 6 => mul (conjGI ((1, -1) : GI)) ((1, -1) : GI)).foldl add
      ((0, 0) : GI) = ((12, 0) : GI)
  decide

/-- Measured transfer matrix: the transfer at site zero is the constant matrix `T36`. -/
theorem transferMat_concrete0 :
    transferMat (cA ⟨0, by omega⟩) (cB ⟨0, by omega⟩) = T36 := by
  decide

/-- Measured transfer matrix: the transfer at every site is the constant matrix `T36`. -/
theorem transferMat_concrete : ∀ (j : Fin 7), transferMat (cA j) (cB j) = T36 := by
  intro j
  have hj : cA j = cA ⟨0, by omega⟩ := rfl
  have hj' : cB j = cB ⟨0, by omega⟩ := rfl
  rw [hj, hj']
  exact transferMat_concrete0

/-- Measured transfer list: the transfer list of the seven sites is seven copies of `T36`. -/
theorem transferList_concrete : transferList cA cB = List.replicate 7 T36 := by
  show (List.ofFn fun j : Fin 7 => transferMat (cA j) (cB j)) = List.replicate 7 T36
  have h : (fun j : Fin 7 => transferMat (cA j) (cB j)) = (fun _ : Fin 7 => T36) := by
    funext j
    exact transferMat_concrete j
  rw [h, List.ofFn_const]

/-! ## C. Measured row-contraction values: a constant vector against the constant matrix
multiplies by `36 · 12 = 432` per site -/

/-- Folding `k` copies of the same Gaussian-integer entry with addition. -/
theorem foldl_add_replicate (c z : GI) (k : ℕ) :
    (List.replicate k c).foldl add z
      = ((z.1 + (k : ℤ) * c.1, z.2 + (k : ℤ) * c.2) : GI) := by
  induction k generalizing z with
  | zero => simp [List.replicate_zero, List.foldl_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    unfold Qatlib.Concepts.DyadicProgram.DyadicContract.add
    rw [Prod.mk.injEq]
    constructor <;> push_cast <;> ring

/-- One step of row contraction of a constant vector against the constant transfer
matrix: an overall multiplication by `432`. -/
theorem row_const (x : GI) (j : Fin 36) :
    row (fun _ => x) T36 j = ((432 * x.1, 432 * x.2) : GI) := by
  show (List.ofFn fun _ : Fin 36 => mul x ((12, 0) : GI)).foldl add ((0, 0) : GI) = _
  rw [List.ofFn_const, foldl_add_replicate]
  show ((0 + (36 : ℤ) * (x.1 * 12 - x.2 * 0), 0 + (36 : ℤ) * (x.1 * 0 + x.2 * 12)) : GI)
    = ((432 * x.1, 432 * x.2) : GI)
  rw [Prod.mk.injEq]
  constructor <;> ring

/-- The first row-contraction step of the initial vector against the constant transfer
matrix: the constant value `(12, 0)`. -/
theorem row_initial (j : Fin 36) : row (initial 36) T36 j = ((12, 0) : GI) := by
  show (List.ofFn fun i : Fin 36 => mul (initial 36 i) ((12, 0) : GI)).foldl add
      ((0, 0) : GI) = ((12, 0) : GI)
  decide

/-- The full row contraction of the initial vector against the constant transfer matrix. -/
theorem row_initial_fun : row (initial 36) T36 = fun _ => ((12, 0) : GI) := by
  funext j
  exact row_initial j

/-- `k` row contractions by the constant matrix multiply the constant vector by `432 ^ k`. -/
theorem foldl_row_const (k : ℕ) (x : GI) :
    (List.replicate k T36).foldl row (fun _ => x)
      = fun _ => ((x.1 * 432 ^ k, x.2 * 432 ^ k) : GI) := by
  induction k generalizing x with
  | zero =>
    simp only [List.replicate_zero, List.foldl_nil]
    funext j
    simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hrow : row (fun _ => x) T36 = fun _ => ((432 * x.1, 432 * x.2) : GI) := by
      funext j
      exact row_const x j
    rw [hrow]
    rw [ih (432 * x.1, 432 * x.2)]
    funext j
    rw [pow_succ]
    rw [Prod.mk.injEq]
    constructor <;> ring

/-- **Measured program output**: the actual row value at the frozen counterexample
parameters is `12 · 432⁶`. -/
theorem overlapProgram_concrete :
    overlapProgram cA cB = ((12 * 432 ^ 6, (0 : ℤ)) : GI) := by
  unfold overlapProgram
  rw [dite_eq_left (by omega : 0 < 6 * 6)]
  rw [transferList_concrete]
  unfold Qatlib.Concepts.DyadicProgram.DyadicContract.scalar Qatlib.Concepts.DyadicProgram.DyadicContract.run
  rw [List.replicate_succ, List.foldl_cons, row_initial_fun, foldl_row_const]
  simp

/-! ## D. The old envelope fails, the new envelope holds -/

/-- The exponent given by the old envelope (the frozen `widthBound`, floor `Nat.log 2`)
at the counterexample parameters. -/
theorem oldWidth_counter : widthBound 7 6 6 0 = 56 := by decide

/-- The exponent given by the corrected envelope (`widthBoundNext`, ceiling `Nat.clog 2`)
at the counterexample parameters. -/
theorem newWidth_counter : Qatlib.Concepts.DyadicOverlap.ArithLedger.widthBoundNext 7 6 6 0 = 77 := by decide

/-- The numerical value of the old magnitude envelope. -/
theorem oldMagnitude_counter : magnitudeBound 7 6 6 0 = 72057594037927936 := by decide

/-- The numerical value of the new magnitude envelope. -/
theorem newMagnitude_counter : Qatlib.Concepts.DyadicOverlap.ArithLedger.magnitudeBoundNext 7 6 6 0 = 151115727451828646838272 := by
  decide

/-- The numerical value of the measured row value. -/
theorem measured_value_counter : 12 * 432 ^ 6 = 77998046721343488 := by decide

/-- The old envelope **fails** on this family: the measured row value strictly exceeds
the old magnitude envelope. -/
theorem oldMagnitudeFails :
    (12 * 432 ^ 6 : ℤ) > magnitudeBound 7 6 6 0 := by
  decide

/-- The corrected envelope **holds** on this family: the measured row value does not
exceed the new magnitude envelope. -/
theorem newMagnitudeHolds :
    (12 * 432 ^ 6 : ℤ) ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.magnitudeBoundNext 7 6 6 0 := by
  decide

/-- The frozen counterexample still stands: the old contract is false as stated
(and is left unchanged). -/
theorem frozen_old_statement_still_false : ¬ Qatlib.Concepts.DyadicOverlap.OverlapContract.clause3Statement :=
  Qatlib.Concepts.DyadicOverlap.OverlapContract.clause3Statement_false

/-! ## E. Endpoint consumption: output events, measured cost, and uniform envelopes -/

/-- Instance of the logged endpoint at the frozen counterexample parameters, giving
item by item the actual counts, event well-formedness, and envelopes. -/
theorem endpoint_counter :
    (overlapTrace cA cB).1 = overlapProgram cA cB
    ∧ logWF (overlapTrace cA cB).2
    ∧ (constructionEv cA cB).length ≤ constructionBound 7 6 6 6
    ∧ (runEv (transferList cA cB)).length ≤ rowBound 7 6 6
    ∧ (overlapTrace cA cB).2.length ≤ eventBound 7 6 6 6
    ∧ (∀ D : ℕ, 6 ≤ D → 6 ≤ D →
        (constructionEv cA cB).length ≤ 12 * 7 * 6 * D ^ 4
        ∧ (runEv (transferList cA cB)).length ≤ 12 * 7 * D ^ 4)
    ∧ BoundedGI (Qatlib.Concepts.DyadicOverlap.ArithLedger.magnitudeBoundNext 7 6 6 0) (overlapProgram cA cB)
    ∧ (∀ (i : Fin 7) (a a' : Fin 6) (b b' : Fin 6),
        BoundedGI (Qatlib.Concepts.DyadicOverlap.ArithLedger.magnitudeBoundNext 7 6 6 0)
          (transferEntry (cA i) (cB i) a a' b b'))
    ∧ (∀ (i : Fin 7) (a a' : Fin 6) (b b' : Fin 6) (k : ℕ), k ≤ 6 →
        BoundedGI (Qatlib.Concepts.DyadicOverlap.ArithLedger.magnitudeBoundNext 7 6 6 0)
          (Qatlib.Concepts.DyadicOverlap.ArithLedger.transferPrefix (cA i) (cB i) a a' b b' k))
    ∧ (∀ j : Fin 36, BoundedGI (Qatlib.Concepts.DyadicOverlap.ArithLedger.magnitudeBoundNext 7 6 6 0) (run (transferList cA cB) j))
    ∧ (∀ (j : Fin 7) (jj : Fin 36) (k : ℕ), k ≤ 36 →
        BoundedGI (Qatlib.Concepts.DyadicOverlap.ArithLedger.magnitudeBoundNext 7 6 6 0) (Qatlib.Concepts.DyadicOverlap.ArithLedger.rowPrefix cA cB j jj k))
    ∧ (∀ e ∈ (overlapTrace cA cB).2, Qatlib.Concepts.DyadicOverlap.ArithLedger.eventBitWidth e ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.widthBoundNext 7 6 6 0 + 1) := by
  obtain ⟨hv, hlog, hc, hr, he, hcounts, hmag, hn0, hd0⟩ :=
    Qatlib.Concepts.DyadicOverlap.ArithLedger.DyadicMpsOverlapProgram.clause3_endpoint 7 6 6 6 0 cA cB cA_hA cB_hB
  obtain ⟨hlogB, hentry, hprefix, hrun, hrowp, hout, hbits⟩ := hmag 6 (le_refl 6) (le_refl 6)
  exact ⟨hv, hlog, hc, hr, he, hcounts, hout, hentry, hprefix, hrun, hrowp, hbits⟩

/-! ## F. Measured partial sums -/

/-- Transfer partial sum: each of the first three physical terms is `(2, 0)`, for a
total of `(6, 0)`. -/
theorem transferPrefix_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.transferPrefix (cA ⟨0, by omega⟩) (cB ⟨0, by omega⟩)
      ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ 3 = ((6, 0) : GI) := by
  decide

/-- Row partial sum: the first row of site `0` is nonzero only on the previous composite
bond, and measures `(12, 0)`. -/
theorem rowPrefix_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.rowPrefix cA cB ⟨0, by omega⟩ ⟨0, by omega⟩ 3 = ((12, 0) : GI) := by
  decide

/-! ## G. Bit widths of the recorded intermediate integers -/

/-- The integer bit width of the measured row value. -/
theorem intBitWidth_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.intBitWidth (12 * 432 ^ 6) = 57 := by decide

/-- The corrected bit-width envelope (including the `+ 1` safety margin). -/
theorem newWidth_plus_one : Qatlib.Concepts.DyadicOverlap.ArithLedger.widthBoundNext 7 6 6 0 + 1 = 78 := by decide

/-- The measured bit width falls within the corrected envelope. -/
theorem intBitWidth_within_new_bound :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.intBitWidth (12 * 432 ^ 6) ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.widthBoundNext 7 6 6 0 + 1 := by decide

/-! ## H. Degenerate branches: the empty chain and zero physical dimension -/

/-- Empty chain: the actual program output is `(1, 0)`. -/
theorem empty_chain_program : overlapProgram emptyTensors emptyTensors = ((1, 0) : GI) := by
  decide

/-- Zero physical dimension: the actual program output is `(0, 0)`. -/
theorem zero_physical_program :
    overlapProgram zeroPhysicalTensors zeroPhysicalTensors = ((0, 0) : GI) := by
  decide

/-- The endpoint gives `(1, 0)` and an empty event log on the empty chain. -/
theorem empty_chain_endpoint :
    overlapTrace emptyTensors emptyTensors = (((1, 0) : GI), []) := by
  obtain ⟨_, _, _, _, _, _, _, hn0, _⟩ := Qatlib.Concepts.DyadicOverlap.ArithLedger.DyadicMpsOverlapProgram.clause3_endpoint 0 2 1 1 0 emptyTensors emptyTensors
    (by intro i s a a'; exact Fin.elim0 i) (by intro i s b b'; exact Fin.elim0 i)
  exact hn0 rfl

/-- The endpoint gives `(0, 0)` at zero physical dimension. -/
theorem zero_physical_endpoint :
    overlapProgram zeroPhysicalTensors zeroPhysicalTensors = ((0, 0) : GI) := by
  obtain ⟨_, _, _, _, _, _, _, _, hd0⟩ :=
    Qatlib.Concepts.DyadicOverlap.ArithLedger.DyadicMpsOverlapProgram.clause3_endpoint 1 0 1 1 0 zeroPhysicalTensors zeroPhysicalTensors
      (by intro i s a a'; exact Fin.elim0 s) (by intro i s b b'; exact Fin.elim0 s)
  exact hd0 rfl (by intro hcontra; exact absurd hcontra (by decide))

/-! ## I. Remaining consumers: zero input, orthogonal pairs, Bell states, and product states with imaginary parts -/

/-- All-zero input: the actual program output is `(0, 0)`. -/
theorem zero_input_program : overlapProgram zeroTensors zeroTensors = ((0, 0) : GI) := by
  decide

/-- Orthogonal pair: the actual program output is `(0, 0)`. -/
theorem orthogonal_program : overlapProgram orthoA orthoB = ((0, 0) : GI) := by
  decide

/-- Unnormalized Bell state: the actual program output is `(2, 0)` (the sum of squared
norms is `2`, not `1`). -/
theorem bell_program : overlapProgram bellTensors bellTensors = ((2, 0) : GI) := by
  decide

/-- Product state with imaginary parts: the actual program output is `(4, 0)`. -/
theorem productI_program : overlapProgram prodITensors prodITensors = ((4, 0) : GI) := by
  decide

/-! ## J. Local well-formedness of the event log (event-by-event semantics) -/

/-- The actual content of a conjugate-negation event: keep the real part, negate the
imaginary part. -/
theorem negEv_concrete :
    negEv ((1, -1) : GI) = [⟨.keep, 1, 0, 1⟩, ⟨.neg, -1, 0, 1⟩] := by
  decide

/-- The endpoint gives an event log that is well-formed event by event (`Ev.wf`). -/
theorem log_wellformed :
    logWF (overlapTrace cA cB).2 := by
  obtain ⟨_, hlog, _, _, _, _, _, _, _⟩ :=
    Qatlib.Concepts.DyadicOverlap.ArithLedger.DyadicMpsOverlapProgram.clause3_endpoint 7 6 6 6 0 cA cB cA_hA cB_hB
  exact hlog

end QatlibTests.InfrastructureDyadicMpsOverlapRegression
