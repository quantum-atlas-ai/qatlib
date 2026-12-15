/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.CoherentVtaa.VtaaStages.PaidStageHistory
public import Qatlib.Concepts.Linear.Solvers.QlsReadoutSpec.Amplification.ActualNestedAmplificationLows

@[expose] public section

/-!
# Amplification of callable coherent prefixes

The compiled prefix supplies the preparation word for amplitude amplification. Each
Grover round visits the same prefix in reverse and again in the forward direction.
The accounting includes the flag reflections in the stage words and the three known
macros in each Grover round, including the negative identity. The exact success law
applies to any orthogonal success projector and any positive initial amplitude within
the stated angular window. History preservation concerns the stages of preparation.
-/

namespace Qatlib.Concepts.CoherentVtaa.VtaaStages

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.QlsReadoutSpec.Amplification
open Qatlib.Concepts.QlsReadoutSpec.ProgramModel (wordAdjoint_eq)

variable {H : Type} [Fintype H] [DecidableEq H] {r m : ℕ}

omit [DecidableEq H] in
/-- Squaring the Euclidean norm after a real scaling multiplies it by the squared scalar. -/
private theorem norm_vec_smul_sq (a : ℝ) (v : QState H) :
    normVec ((a : ℂ) • v) ^ 2 = a ^ 2 * normVec v ^ 2 := by
  change ‖toEuclidean_fromVec ((a : ℂ) • v)‖ ^ 2 = a ^ 2 * ‖toEuclidean_fromVec v‖ ^ 2
  have h : toEuclidean_fromVec ((a : ℂ) • v) = (a : ℂ) • toEuclidean_fromVec v := rfl
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The actual amplified prefix word has the exact odd-angle success probability for an
arbitrary orthogonal projector in the no-overshoot window. -/
theorem amplified_prefix_success (f : StageFrame H m) (n : ℕ) (hn : n ≤ m)
    {ψ : QState H} (hψ : Normalized ψ) {P : Matrix H H ℂ} (hP : IsOrthogonalProjector P)
    (k : ℕ) {a : ℝ} (ha : 0 < a)
    (hamp : normVec (P *ᵥ clockState f.baseOracles (paidPrefix f n hn) ψ) = a)
    (hwindow : ((2 * k + 1 : ℕ) : ℝ) * Real.arcsin a ≤ Real.pi / 2) :
    normVec (P *ᵥ clockState f.baseOracles (aaWord (paidPrefix f n hn) ψ P k) ψ) ^ 2 =
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.arcsin a) ^ 2 := by
  have h := Clause5ActualNestedAmplification_answer H m f.baseOracles (paidPrefix f n hn)
    ψ P k f.base_oracles_unitary (paid_prefix_legal f n hn) hψ hP
  simp only [hamp] at h
  have hray := (h hwindow).2.1
  rw [hray]
  have hρ : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcoef : ((2 * k + 1 : ℕ) : ℂ) * (gainLoss (2 * k + 1) a : ℂ) =
      ((Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.arcsin a) / a : ℝ) : ℂ) := by
    have hReal : ((2 * k + 1 : ℕ) : ℝ) * gainLoss (2 * k + 1) a =
        Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.arcsin a) / a := by
      rw [gainLoss, ite_eq_right ha.ne']
      field_simp [ha.ne', hρ]
    exact_mod_cast hReal
  rw [hcoef, norm_vec_smul_sq, hamp]
  field_simp [ha.ne']

/-- The paid prefix invokes a stage once and in the forward direction if its slot was reached. -/
theorem paid_prefix_directional_calls (f : StageFrame H m) (n : ℕ) (hn : n ≤ m)
    (j : ℕ) (inverse : Bool) :
    directionalCalls (paidPrefix f n hn) j inverse =
      if j < n ∧ inverse = false then 1 else 0 := by
  induction n with
  | zero => simp [paidPrefix, directionalCalls]
  | succ n ih =>
    rw [paidPrefix, directional_calls_append, ih, compile_stage_directional_calls]
    cases inverse
    · by_cases hj : j < n
      · have hne : n ≠ j := by omega
        simp [hj, hne, show j < n + 1 by omega]
      · by_cases heq : n = j
        · subst j
          simp
        · simp [hj, heq, show ¬j < n + 1 by omega]
    · simp

/-- Concatenating copies of a word multiplies every instruction count by the number of copies. -/
private theorem count_repeated {α : Type} (predicate : α → Bool) (w : List α) (k : ℕ) :
    (List.replicate k w).flatten.countP predicate = k * w.countP predicate := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- An amplified prefix visits each reached slot `k+1` times forward and `k` times backward.
Unreached slots have no queries. -/
theorem amplified_prefix_directional_calls (f : StageFrame H m) (n : ℕ) (hn : n ≤ m)
    (ψ : QState H) (P : Matrix H H ℂ) (k j : ℕ) (inverse : Bool) :
    directionalCalls (aaWord (paidPrefix f n hn) ψ P k) j inverse =
      if j < n then k + (if inverse then 0 else 1) else 0 := by
  have repeatCount (w : Word H 1) :
      directionalCalls (List.replicate k w).flatten j inverse =
        k * directionalCalls w j inverse := count_repeated _ w k
  simp only [aaWord, directional_calls_append, repeatCount, directional_calls_adjoint,
    paid_prefix_directional_calls,
    show ∀ U : Matrix (Space H 1) (Space H 1) ℂ,
      directionalCalls [.known U] j inverse = 0 from fun _ => rfl]
  by_cases hj : j < n <;> cases inverse <;> simp [hj]
  exact Nat.add_comm _ _

omit [Fintype H] [DecidableEq H] in
/-- Charge each visit to slot `j` at that slot's dyadic duration. -/
def dyadicSlotCharge (w : Word H r) (j : ℕ) : ℕ :=
  (directionalCalls w j false + directionalCalls w j true) * 2 ^ j

/-- Each reached slot contributes `(2*k+1) * 2^j` of access time. The adjoint exchanges the
directional counts and leaves the dyadic charge unchanged. -/
theorem amplified_prefix_dyadic_charge (f : StageFrame H m) (n : ℕ) (hn : n ≤ m)
    (ψ : QState H) (P : Matrix H H ℂ) (k j : ℕ) :
    let w := aaWord (paidPrefix f n hn) ψ P k
    dyadicSlotCharge (wordAdjoint w) j = dyadicSlotCharge w j ∧
      dyadicSlotCharge w j = if j < n then (2 * k + 1) * 2 ^ j else 0 := by
  dsimp only
  constructor
  · simp [dyadicSlotCharge, directional_calls_adjoint, Nat.add_comm]
  · by_cases hj : j < n
    · simp [dyadicSlotCharge, amplified_prefix_directional_calls, hj]
      ring
    · simp [dyadicSlotCharge, amplified_prefix_directional_calls, hj]

omit [Fintype H] [DecidableEq H] in
/-- Known gate counts add under concatenation. -/
private theorem gate_count_append (w v : Word H r) :
    gateCount (w ++ v) = gateCount w + gateCount v :=
  List.countP_append

omit [Fintype H] [DecidableEq H] in
/-- Reversal preserves the number of known gate macros. -/
private theorem gate_count_adjoint (w : Word H r) : gateCount (wordAdjoint w) = gateCount w := by
  unfold gateCount
  rw [wordAdjoint_eq, List.countP_map, List.countP_reverse]
  apply congrArg (fun p => w.countP p)
  funext s
  cases s <;> rfl

/-- Each paid stage contributes two flag reflection macros. -/
theorem paid_prefix_gate_count (f : StageFrame H m) (n : ℕ) (hn : n ≤ m) :
    gateCount (paidPrefix f n hn) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paidPrefix, gate_count_append, ih, compile_stage_macro_count]
    omega

/-- Each Grover round pays for two more prefix executions and three additional known macros.
The adjoint pays the same macro cost. -/
theorem amplified_prefix_gate_count (f : StageFrame H m) (n : ℕ) (hn : n ≤ m)
    (ψ : QState H) (P : Matrix H H ℂ) (k : ℕ) :
    let w := aaWord (paidPrefix f n hn) ψ P k
    gateCount (wordAdjoint w) = gateCount w ∧ gateCount w = (2 * k + 1) * (2 * n) + 3 * k := by
  dsimp only
  refine ⟨gate_count_adjoint _, ?_⟩
  have repeatCount (w : Word H 1) :
      gateCount (List.replicate k w).flatten = k * gateCount w := count_repeated _ w k
  simp only [aaWord, gate_count_append, repeatCount, gate_count_adjoint, paid_prefix_gate_count,
    show ∀ U : Matrix (Space H 1) (Space H 1) ℂ, gateCount [.known U] = 1 from fun _ => rfl]
  ring

end Qatlib.Concepts.CoherentVtaa.VtaaStages
