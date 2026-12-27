/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.PhaseUnitary
public import Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.EqualWeightDecomposition
public import Qatlib.Papers.TruncTaylor14.PrepareSelect.RoutedSelect

@[expose] public section

/-!
# Taylor SELECT from a reversible row table with phases

For the sparse case of [BerryEtAl2015Taylor], p. 4, Eq. (25), each self-inverse
Hermitian one-sparse term determines a permutation of the basis and a unit complex
phase in each row. An unconditional row query exchanges a blank answer with
the column and exact phase. Two controlled gates apply the phase and exchange
the addresses while conjugating the phase code. A second query clears the
answer, for both active and inactive controls.

The costs below count calls to the row table of the decomposed terms, swaps of
registers and diagonal phase operations as macros. Constructing that table from
an oracle for the original Hamiltonian and synthesizing the phases to finite
precision are separate tasks.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Classical Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath renaming Ket → basisState
open Qatlib.Foundations.MatrixAlgebra.PhaseUnitary (diagonal_unitary)
open Qatlib.Papers.SparseHam05.MainResults (OneSparse ColSparse)
open Qatlib.Papers.TruncTaylor14.PrepareSelectCount
open Qatlib.Papers.TruncTaylor14.PrepareSelect
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QspSimulation.Achievability

namespace Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.PhasedSelect

/-- The column and value of the unique nonzero entry in each row of each term. -/
structure Rows (L N : ℕ) where
  /-- The column returned by a row lookup. -/
  column : Fin L → Fin N → Fin N
  /-- The matrix entry in that column. -/
  phase : Fin L → Fin N → ℂ
  /-- Traversing the same edge twice restores the row index. -/
  reverse : ∀ j, Function.Involutive (column j)
  /-- Reversing an edge conjugates its phase. -/
  conjugate : ∀ j i, phase j (column j i) = star (phase j i)
  /-- Each stored value has unit modulus. -/
  modulus : ∀ j i, ‖phase j i‖ = 1

variable {K L N : ℕ}

/-- The matrix obtained by placing each stored phase in its designated column. -/
def Rows.matrix (R : Rows L N) (j : Fin L) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i k => if k = R.column j i then R.phase j i else 0

/-- Every Hermitian one-sparse involution has an exact row table on its original register. -/
theorem rows_of_terms (V : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (hs : ∀ j, OneSparse (V j)) (hh : ∀ j, (V j).IsHermitian) (hi : ∀ j, V j * V j = 1) :
    ∃ R : Rows L N, R.matrix = V := by
  have entry (j : Fin L) (i : Fin N) : ∃ k, V j i k ≠ 0 := by
    by_contra! h
    have e := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) (hi j)
    simp [Matrix.mul_apply, h] at e
  choose σ hσ using entry
  have unique (j : Fin L) (i k : Fin N) (hk : V j i k ≠ 0) : k = σ j i :=
    Finset.card_le_one.mp ((hs j).1 i) k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      (σ j i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ j i⟩)
  have back (j : Fin L) : Function.Involutive (σ j) := by
    intro i
    refine (unique j (σ j i) i ?_).symm
    intro hz
    apply hσ j i
    rw [← (hh j).apply i (σ j i), hz, star_zero]
  have unit (j : Fin L) (i : Fin N) : ‖V j i (σ j i)‖ = 1 := by
    have h : V j i (σ j i) * V j (σ j i) i = 1 := by
      have hc : (V j * V j) i i = 1 := by rw [hi, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ j i)] at hc
      · exact hc
      · intro k _ hk
        rw [show V j i k = 0 from by_contra fun h => hk (unique j i k h), zero_mul]
      · simp
    rw [← (hh j).apply (σ j i) i] at h
    have hn := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg (V j i (σ j i))]
  let R : Rows L N :=
    ⟨σ, fun j i => V j i (σ j i), back,
      fun j i => by rw [back j i]; exact ((hh j).apply (σ j i) i).symm, unit⟩
  refine ⟨R, ?_⟩
  funext j
  ext i k
  change (if k = σ j i then V j i (σ j i) else 0) = V j i k
  split
  · subst k
    rfl
  · next h => exact (of_not_not (fun h' => h (unique j i k h'))).symm

/-- On an arbitrary superposition, each output amplitude samples just one input amplitude. -/
theorem Rows.apply (R : Rows L N) (j : Fin L) (ψ : Fin N → ℂ) (i : Fin N) :
    (R.matrix j *ᵥ ψ) i = R.phase j i * ψ (R.column j i) := by
  simp [matrix, Matrix.mulVec, dotProduct, ite_mul]

/-- On a basis state the phase is the conjugate of the input row's entry. -/
theorem Rows.apply_ket (R : Rows L N) (j : Fin L) (i : Fin N) :
    R.matrix j *ᵥ basisState i = star (R.phase j i) • basisState (R.column j i) := by
  funext k
  rw [R.apply]
  by_cases h : k = R.column j i
  · subst k
    simp [basisState, R.reverse j i, R.conjugate]
  · have hk : R.column j k ≠ i := fun he => h (by rw [← he, R.reverse j k])
    simp [basisState, h, hk]

/-- The matrix recovered from a table is a diagonal phase times an involutive permutation. -/
theorem Rows.matrix_factorization (R : Rows L N) (j : Fin L) :
    R.matrix j = diagonal (R.phase j) * permMatrix (R.column j) := by
  ext i k
  rw [Matrix.diagonal_mul]
  by_cases h : k = R.column j i
  · subst k
    simp [matrix, permMatrix, R.reverse j i]
  · have hk : i ≠ R.column j k := fun he => h (by rw [he, R.reverse j k])
    simp [matrix, permMatrix, h, hk]

/-- All term matrices from the row table are unitary. -/
theorem Rows.matrix_unitary (R : Rows L N) (j : Fin L) :
    R.matrix j ∈ unitaryGroup (Fin N) ℂ := by
  rw [R.matrix_factorization]
  exact (unitaryGroup (Fin N) ℂ).mul_mem (diagonal_unitary _ (R.modulus j))
    (permMatrix_unitary (R.reverse j))

namespace Rows

/-- An exact phase code is one of the finitely many values present in the table. -/
abbrev Code (R : Rows L N) :=
  ↥(Set.range fun p : Fin L × Fin N => R.phase p.1 p.2)

/-- The code for row `i` of term `j`. -/
def code (R : Rows L N) (j : Fin L) (i : Fin N) : R.Code :=
  ⟨R.phase j i, ⟨(j, i), rfl⟩⟩

/-- Conjugation preserves the code alphabet by the reverse-edge property. -/
def reverseCode (R : Rows L N) (p : R.Code) : R.Code :=
  ⟨star p.1, by
    obtain ⟨⟨j, i⟩, hi⟩ := p.2
    exact ⟨(j, R.column j i), (R.conjugate j i).trans (congrArg star hi)⟩⟩

private theorem reverse_code (R : Rows L N) (j : Fin L) (i : Fin N) :
    R.reverseCode (R.code j i) = R.code j (R.column j i) :=
  Subtype.ext (R.conjugate j i).symm

/-- The answer register holds either a blank or a column paired with its row phase. -/
abbrev Answer (R : Rows L N) := Option (Fin N × R.Code)

/-- Reusing one answer register costs at most this many basis states, independently
of the number of Taylor positions. This is a dimension bound for an exact alphabet. -/
theorem answer_card_le (R : Rows L N) : Fintype.card R.Answer ≤ N * (L * N) + 1 := by
  have hc : Fintype.card R.Code ≤ L * N := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (Fintype.card_range_le fun p : Fin L × Fin N => R.phase p.1 p.2)
  simp only [Answer, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left N hc) 1

/-- Coordinates for one controlled query. Only the system index changes during
an exchange. The other registers select the term and the Boolean control. The
factor records whether the coefficient phase is included in the query. -/
structure Layout (L N : ℕ) (S B : Type) where
  /-- Split a state into its system address and the remaining registers. -/
  axes : S ≃ Fin N × B
  /-- The control of the two gates between table queries. -/
  active : B → Bool
  /-- The requested term index. -/
  label : B → Fin L
  /-- The fixed phase per active application. -/
  factor : ℂ
  /-- The extra phase has unit modulus. -/
  norm_factor : ‖factor‖ = 1

/-- The input registers extended by a single reusable answer register. -/
abbrev WorkAt (R : Rows L N) (S : Type) := S × R.Answer

section Layout

variable {S B : Type}

/-- Read a row using the address and term axes, independently of the control bit. -/
def answerAt (R : Rows L N) (p : Layout L N S B) (x : S) : R.Answer :=
  let i := (p.axes x).1
  let j := p.label (p.axes x).2
  some (R.column j i, R.code j i)

/-- Reversible table access on the whole workspace interchanges the blank and the true answer. -/
def lookupAt (R : Rows L N) (p : Layout L N S B) (y : R.WorkAt S) : R.WorkAt S :=
  (y.1, Equiv.swap none (R.answerAt p y.1) y.2)

private theorem lookup_involutive (R : Rows L N) (p : Layout L N S B) :
    Function.Involutive (R.lookupAt p) := by
  intro y
  simp [lookupAt]

variable [Fintype S] [DecidableEq S]

/-- The unconditional row access primitive. It returns data without moving the input address. -/
def queryAt (R : Rows L N) (p : Layout L N S B) : Matrix (R.WorkAt S) (R.WorkAt S) ℂ :=
  permMatrix (R.lookupAt p)

/-- The row access permutation is unitary on every answer state. -/
theorem queryAt_unitary (R : Rows L N) (p : Layout L N S B) :
    R.queryAt p ∈ unitaryGroup (R.WorkAt S) ℂ :=
  permMatrix_unitary (R.lookup_involutive p)

/-- With a blank answer, the query loads the column and phase while
preserving all the original registers. -/
theorem queryAt_load (R : Rows L N) (p : Layout L N S B) (x : S) :
    R.queryAt p *ᵥ basisState (x, none) = basisState (x, R.answerAt p x) := by
  refine (applyGate_permMatrix_ket (R.lookup_involutive p) (x, none)).trans ?_
  simp [lookupAt]

/-- Repeating a lookup on the matching address erases its answerAt. -/
theorem queryAt_unload (R : Rows L N) (p : Layout L N S B) (x : S) :
    R.queryAt p *ᵥ basisState (x, R.answerAt p x) = basisState (x, none) := by
  refine (applyGate_permMatrix_ket (R.lookup_involutive p) (x, R.answerAt p x)).trans ?_
  simp [lookupAt]

/-- On an active control, exchange the addresses and conjugate the phase code. -/
def exchangeAt (R : Rows L N) (p : Layout L N S B) : R.WorkAt S → R.WorkAt S
  | (x, none) => (x, none)
  | (x, some (k, c)) =>
    if p.active (p.axes x).2 then
      (p.axes.symm (k, (p.axes x).2), some ((p.axes x).1, R.reverseCode c))
    else (x, some (k, c))

omit [Fintype S] [DecidableEq S] in
private theorem exchange_involutive (R : Rows L N) (p : Layout L N S B) :
    Function.Involutive (R.exchangeAt p) := by
  rintro ⟨x, _ | ⟨k, c⟩⟩
  · rfl
  · have h : R.reverseCode (R.reverseCode c) = c := Subtype.ext (star_star c.val)
    cases hb : p.active (p.axes x).2 <;> simp [exchangeAt, h, hb]

/-- The active branch applies the input-column phase and the selected fixed factor. -/
def multiplierAt (R : Rows L N) (p : Layout L N S B) (y : R.WorkAt S) : ℂ :=
  match y.2 with
  | none => 1
  | some (_, c) => if p.active (p.axes y.1).2 then p.factor * star c.val else 1

omit [Fintype S] [DecidableEq S] in
private theorem multiplier_norm (R : Rows L N) (p : Layout L N S B) (y : R.WorkAt S) :
    ‖R.multiplierAt p y‖ = 1 := by
  rcases y with ⟨x, _ | ⟨k, c⟩⟩
  · simp [multiplierAt]
  · obtain ⟨⟨j, i⟩, hi⟩ := c.2
    have hp : ‖c.val‖ = 1 := by rw [← hi]; exact R.modulus j i
    cases hb : p.active (p.axes x).2 <;> simp [multiplierAt, hb, p.norm_factor, hp]

/-- In matrix product order the rightmost query loads, followed by a diagonal
phase, an exchange of addresses with code conjugation, and the erasing query. -/
def portWordAt (R : Rows L N) (p : Layout L N S B) : List (AdjointStep (R.WorkAt S)) :=
  [.forward, .gate (permMatrix (R.exchangeAt p)), .gate (diagonal (R.multiplierAt p)), .forward]

omit [Fintype S] in
/-- Each fixed-port control takes two row lookups and two fixed macros. -/
theorem portWordAt_cost (R : Rows L N) (p : Layout L N S B) :
    adjointQueryCount (R.portWordAt p) = 2 ∧ adjointGateCount (R.portWordAt p) = 2 :=
  ⟨rfl, rfl⟩

/-- Both macros of the four-instruction row circuit are unitary. -/
theorem portWordAt_well_formed (R : Rows L N) (p : Layout L N S B) :
    WellFormedAdjointCircuit (R.portWordAt p) := by
  simp [portWordAt, permMatrix_unitary (R.exchange_involutive p),
    diagonal_unitary (R.multiplierAt p) (R.multiplier_norm p)]

/-- Attach a blank answer without changing the system, order bits or term indices. -/
def cleanAt (R : Rows L N) (S : Type) [DecidableEq S] : Matrix (R.WorkAt S) S ℂ :=
  Matrix.of fun y x => basisState (x, none) y

/-- The clean embedding preserves every amplitude and is zero away from blank answers. -/
theorem cleanAt_apply (R : Rows L N) (S : Type) [Fintype S] [DecidableEq S]
    (ψ : S → ℂ) (y : R.WorkAt S) :
    (R.cleanAt S *ᵥ ψ) y = if y.2 = none then ψ y.1 else 0 := by
  rcases y with ⟨x, _ | a⟩ <;> simp [cleanAt, Matrix.mulVec, dotProduct, basisState]

private theorem basis_entry {I J : Type} [Fintype I] [DecidableEq I]
    (M : Matrix J I ℂ) (j : J) (i : I) : (M *ᵥ basisState i) j = M j i := by
  simp [basisState, Matrix.mulVec, dotProduct]

/-- Attaching the blank answer is an isometry on the complete SELECT input. -/
theorem cleanAt_isometry (R : Rows L N) (S : Type) [Fintype S] [DecidableEq S] :
    (R.cleanAt S)ᴴ * R.cleanAt S = 1 := by
  ext x y
  change ((R.cleanAt S)ᴴ *ᵥ basisState (y, none)) x = _
  rw [basis_entry, Matrix.conjTranspose_apply]
  simp [cleanAt, basisState, Matrix.one_apply, eq_comm]

private theorem basis_perm {I : Type} [Fintype I] [DecidableEq I] {σ : I → I}
    (hσ : Function.Involutive σ) (x : I) :
    permMatrix σ *ᵥ basisState x = basisState (σ x) :=
  applyGate_permMatrix_ket hσ x

private theorem basis_phase {I : Type} [Fintype I] [DecidableEq I] (d : I → ℂ) (x : I) :
    diagonal d *ᵥ basisState x = d x • basisState x := by
  funext y
  rw [basis_entry]
  by_cases h : y = x
  · subst y
    simp [basisState]
  · simp [basisState, h]

/-- The system moves to the corresponding column exactly on the active branch. -/
def destinationAt (R : Rows L N) (p : Layout L N S B) (x : S) : S :=
  let (i, b) := p.axes x
  p.axes.symm (if p.active b then R.column (p.label b) i else i, b)

omit [Fintype S] [DecidableEq S] in
private theorem exchange_answer (R : Rows L N) (p : Layout L N S B) (x : S) :
    R.exchangeAt p (x, R.answerAt p x) =
      (R.destinationAt p x, R.answerAt p (R.destinationAt p x)) := by
  cases h : p.active (p.axes x).2 <;>
    simp [answerAt, destinationAt, h, exchangeAt, R.reverse _ (p.axes x).1, reverse_code]

private theorem port_basis (R : Rows L N) (p : Layout L N S B) (x : S) :
    evaluate (R.queryAt p) (R.portWordAt p) *ᵥ basisState (x, none) =
      R.multiplierAt p (x, R.answerAt p x) • basisState (R.destinationAt p x, none) := by
  simp only [portWordAt, evaluate, instructionMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    queryAt_load, basis_phase, Matrix.mulVec_smul, basis_perm (R.exchange_involutive p)]
  rw [R.exchange_answer, R.queryAt_unload]

/-- A four-instruction row word implements the matrix certified by its entries
and restores the answer register. -/
theorem portWordAt_clean (R : Rows L N) (p : Layout L N S B) (U : Matrix S S ℂ)
    (hu : ∀ x y, U y x =
      R.multiplierAt p (x, R.answerAt p x) * basisState (R.destinationAt p x) y) :
    evaluate (R.queryAt p) (R.portWordAt p) * R.cleanAt S = R.cleanAt S * U := by
  ext y x
  change (evaluate (R.queryAt p) (R.portWordAt p) *ᵥ basisState (x, none)) y =
    (R.cleanAt S *ᵥ fun z => U z x) y
  rw [R.port_basis, R.cleanAt_apply, hu]
  rcases y with ⟨z, _ | a⟩ <;> simp [basisState]

private theorem portWord_adjoint_clean (R : Rows L N) (p : Layout L N S B)
    (U : Matrix S S ℂ) (hU : U ∈ unitaryGroup S ℂ)
    (hw : evaluate (R.queryAt p) (R.portWordAt p) * R.cleanAt S = R.cleanAt S * U) :
    (evaluate (R.queryAt p) (R.portWordAt p))ᴴ * R.cleanAt S = R.cleanAt S * Uᴴ := by
  have hW := (R.portWordAt_well_formed p).evaluate_unitary (R.queryAt_unitary p)
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hW
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
  let W := evaluate (R.queryAt p) (R.portWordAt p)
  calc
    Wᴴ * R.cleanAt S = Wᴴ * (R.cleanAt S * (U * Uᴴ)) := by rw [hU, Matrix.mul_one]
    _ = R.cleanAt S * Uᴴ := by
      rw [← Matrix.mul_assoc (R.cleanAt S), ← hw, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show Wᴴ * W = 1 from hW, Matrix.one_mul]

/-- The fixed gates of a routed circuit ignore the extra answer register. -/
def extendStepAt (R : Rows L N) : AdjointStep S → AdjointStep (R.WorkAt S)
  | .gate V => .gate (blockDiagonal fun _ : R.Answer => V)
  | .forward => .forward
  | .backward => .backward

private theorem extend_gate_clean (R : Rows L N) (V : Matrix S S ℂ) :
    blockDiagonal (fun _ : R.Answer => V) * R.cleanAt S = R.cleanAt S * V := by
  ext y x
  change (blockDiagonal (fun _ : R.Answer => V) *ᵥ basisState (x, none)) y =
    (R.cleanAt S *ᵥ fun z => V z x) y
  rw [basis_entry, cleanAt_apply, blockDiagonal_apply]

private theorem extend_gate_unitary {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] {V : Matrix I I ℂ} (h : V ∈ unitaryGroup I ℂ) :
    blockDiagonal (fun _ : A => V) ∈ unitaryGroup (I × A) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul]
  simpa only [h] using! (blockDiagonal_one (m := I) (o := A) (α := ℂ))

private theorem extended_semantics (R : Rows L N) (p : Layout L N S B)
    (U : Matrix S S ℂ) (hU : U ∈ unitaryGroup S ℂ)
    (hw : evaluate (R.queryAt p) (R.portWordAt p) * R.cleanAt S = R.cleanAt S * U)
    (cs : List (AdjointStep S)) :
    evaluate (evaluate (R.queryAt p) (R.portWordAt p)) (cs.map R.extendStepAt) * R.cleanAt S =
      R.cleanAt S * evaluate U cs := by
  induction cs with
  | nil => simp [evaluate]
  | cons c cs ih =>
    rw [List.map_cons, evaluate, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, evaluate,
      ← Matrix.mul_assoc (R.cleanAt S)]
    cases c with
    | gate V => rw [show instructionMatrix _ (R.extendStepAt (.gate V)) * R.cleanAt S =
        R.cleanAt S * V from R.extend_gate_clean V]; rfl
    | forward => simp only [extendStepAt, instructionMatrix, hw]
    | backward => simp only [extendStepAt, instructionMatrix, R.portWord_adjoint_clean p U hU hw]

private theorem extended_counts (R : Rows L N) (cs : List (AdjointStep S)) :
    adjointQueryCount (cs.map R.extendStepAt) = adjointQueryCount cs ∧
    adjointGateCount (cs.map R.extendStepAt) = adjointGateCount cs ∧
    (WellFormedAdjointCircuit cs → WellFormedAdjointCircuit (cs.map R.extendStepAt)) := by
  induction cs with
  | nil => exact ⟨rfl, rfl, fun _ => WellFormedAdjointCircuit.nil⟩
  | cons c cs ih =>
    obtain ⟨hq, hg, hw⟩ := ih
    cases c with
    | gate V =>
      simp only [List.map_cons, extendStepAt, adjointQueryCount, adjointGateCount,
        WellFormedAdjointCircuit.gate_cons_iff, hq, hg, true_and]
      exact fun h => ⟨extend_gate_unitary h.1, hw h.2⟩
    | forward => simpa [extendStepAt, adjointQueryCount, adjointGateCount, hq, hg] using hw
    | backward => simpa [extendStepAt, adjointQueryCount, adjointGateCount, hq, hg] using hw

/-- Replace each fixed-port SELECT query by the row-table word, and each
backward query by the actual adjoint of that word. -/
def compileAt (R : Rows L N) (p : Layout L N S B)
    (cs : List (AdjointStep S)) :
    List (AdjointStep (R.WorkAt S)) :=
  substituteAdjointCircuit (R.portWordAt p) (cs.map R.extendStepAt)

/-- The compilation intertwines evaluations on the clean subspace for arbitrary
words, with two row queries and two new macros per controlled term access. -/
theorem compileAt_correct (R : Rows L N) (p : Layout L N S B)
    (U : Matrix S S ℂ) (hU : U ∈ unitaryGroup S ℂ)
    (hW : evaluate (R.queryAt p) (R.portWordAt p) * R.cleanAt S = R.cleanAt S * U)
    (cs : List (AdjointStep S)) :
    evaluate (R.queryAt p) (R.compileAt p cs) * R.cleanAt S =
      R.cleanAt S * evaluate U cs ∧
    adjointQueryCount (R.compileAt p cs) = 2 * adjointQueryCount cs ∧
    adjointGateCount (R.compileAt p cs) = adjointGateCount cs + 2 * adjointQueryCount cs ∧
    (WellFormedAdjointCircuit cs → WellFormedAdjointCircuit (R.compileAt p cs)) := by
  obtain ⟨h, hq, hg, hw⟩ := substitute_adjoint_evaluate_cost (R.queryAt p) (R.portWordAt p)
    (cs.map R.extendStepAt)
  obtain ⟨hq', hg', hw'⟩ := R.extended_counts cs
  obtain ⟨cq, cg⟩ := R.portWordAt_cost p
  unfold compileAt
  rw [h, hq, hg, hq', hg', cq, cg, Nat.mul_comm (adjointQueryCount cs) 2]
  exact ⟨R.extended_semantics p U hU hW cs, rfl, rfl, fun hc => hw (R.portWordAt_well_formed p) (hw' hc)⟩

end Layout

/-- The original SELECT registers and a single reusable answer register. -/
abbrev Work (R : Rows L N) (K : ℕ) := R.WorkAt (TTWs K L (Fin N))

/-- In the routed SELECT, the chosen position supplies a control bit and a term
digit. The active branch adds the Taylor coefficient phase. -/
def selectLayout (port : Fin K) :
    Layout L N (TTWs K L (Fin N)) ((Fin K → Bool) × TTIdx K L) where
  axes := Equiv.refl _
  active b := b.1 port
  label b := b.2 port
  factor := -Complex.I
  norm_factor := by simp

/-- The digit at the fixed port selects a term independently of the control bit. -/
def answer (R : Rows L N) (port : Fin K) (x : TTWs K L (Fin N)) : R.Answer :=
  some (R.column (x.2.2 port) x.1, R.code (x.2.2 port) x.1)

/-- The reversible fixed-port lookup on all answer states. -/
abbrev lookup (R : Rows L N) (port : Fin K) := R.lookupAt (selectLayout port)

/-- The unconditional row query on the routed SELECT registers. -/
abbrev query (R : Rows L N) (port : Fin K) := R.queryAt (selectLayout port)

/-- The row access permutation is unitary on every answer state. -/
theorem query_unitary (R : Rows L N) (port : Fin K) :
    R.query port ∈ unitaryGroup (R.Work K) ℂ :=
  R.queryAt_unitary (selectLayout port)

/-- Load the column and phase without changing any input register. -/
theorem query_load (R : Rows L N) (port : Fin K) (x : TTWs K L (Fin N)) :
    R.query port *ᵥ basisState (x, none) = basisState (x, R.answer port x) :=
  R.queryAt_load (selectLayout port) x

/-- Erase the answer by looking up the same row. -/
theorem query_unload (R : Rows L N) (port : Fin K) (x : TTWs K L (Fin N)) :
    R.query port *ᵥ basisState (x, R.answer port x) = basisState (x, none) :=
  R.queryAt_unload (selectLayout port) x

/-- The fixed-port address exchange and code conjugation. -/
abbrev exchange (R : Rows L N) (port : Fin K) := R.exchangeAt (selectLayout port)

/-- The fixed-port diagonal phase function. -/
abbrev multiplier (R : Rows L N) (port : Fin K) := R.multiplierAt (selectLayout port)

/-- The four-instruction word for one controlled Taylor operation. -/
abbrev portWord (R : Rows L N) (port : Fin K) := R.portWordAt (selectLayout port)

/-- Each fixed-port control takes two row lookups and two fixed macros. -/
theorem portWord_cost (R : Rows L N) (port : Fin K) :
    adjointQueryCount (R.portWord port) = 2 ∧ adjointGateCount (R.portWord port) = 2 :=
  R.portWordAt_cost (selectLayout port)

/-- Both macros of the four-instruction row circuit are unitary. -/
theorem portWord_well_formed (R : Rows L N) (port : Fin K) :
    WellFormedAdjointCircuit (R.portWord port) :=
  R.portWordAt_well_formed (selectLayout port)

/-- Attach the blank answer to the original SELECT registers. -/
abbrev clean (R : Rows L N) (K : ℕ) := R.cleanAt (TTWs K L (Fin N))

/-- Off the blank answer subspace every input amplitude vanishes. -/
theorem clean_apply (R : Rows L N) (K : ℕ) (ψ : TTWs K L (Fin N) → ℂ) (y : R.Work K) :
    (R.clean K *ᵥ ψ) y = if y.2 = none then ψ y.1 else 0 :=
  R.cleanAt_apply _ ψ y

/-- The initial blank answer preserves the inner product. -/
theorem clean_isometry (R : Rows L N) (K : ℕ) :
    (R.clean K)ᴴ * R.clean K = 1 :=
  R.cleanAt_isometry _

/-- The unique occupied entry in a column is the conjugate of the input row phase. -/
theorem matrix_entry (R : Rows L N) (j : Fin L) (i k : Fin N) :
    R.matrix j k i = star (R.phase j i) * basisState (R.column j i) k := by
  have h := congrFun (R.apply_ket j i) k
  rw [basis_entry] at h
  exact h

private theorem select_entry (R : Rows L N) (port : Fin K) (x y : TTWs K L (Fin N)) :
    selStep K L (Fin N) (taylorTerms R.matrix) port y x =
      R.multiplier port (x, R.answer port x) *
        basisState (R.destinationAt (selectLayout port) x) y := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨k, b⟩
  by_cases h : b = a
  · subst b
    cases hbit : a.1 port
    · simp [selStep, hbit, Matrix.one_apply, multiplier, multiplierAt, answer, basisState,
        destinationAt, selectLayout]
    · simp [selStep, hbit, taylorTerms, R.matrix_entry, multiplier, multiplierAt, answer,
        code, basisState, destinationAt, selectLayout]
      split <;> simp
  · simp [selStep, Matrix.blockDiagonal_apply, h, basisState, destinationAt, selectLayout]

/-- One controlled Taylor operation, including its `-i` phase, with the answer
register returned to blank. This matrix identity holds on the whole input space. -/
theorem portWord_clean (R : Rows L N) (port : Fin K) :
    evaluate (R.query port) (R.portWord port) * R.clean K =
      R.clean K * selStep K L (Fin N) (taylorTerms R.matrix) port :=
  R.portWordAt_clean (selectLayout port) _ (R.select_entry port)

/-- Lift a gate to the SELECT input with a passive answer register. -/
abbrev extendStep (R : Rows L N) : AdjointStep (TTWs K L (Fin N)) → AdjointStep (R.Work K) :=
  R.extendStepAt

/-- Compile an arbitrary routed SELECT word, including all its backward calls. -/
abbrev compile (R : Rows L N) (port : Fin K) := R.compileAt (selectLayout port)

/-- The compilation intertwines evaluations on the clean subspace for arbitrary
words, with two row queries and two new macros per controlled term access. -/
theorem compile_correct (R : Rows L N) (port : Fin K)
    (cs : List (AdjointStep (TTWs K L (Fin N)))) :
    evaluate (R.query port) (R.compile port cs) * R.clean K =
      R.clean K * evaluate (selStep K L (Fin N) (taylorTerms R.matrix) port) cs ∧
    adjointQueryCount (R.compile port cs) = 2 * adjointQueryCount cs ∧
    adjointGateCount (R.compile port cs) = adjointGateCount cs + 2 * adjointQueryCount cs ∧
    (WellFormedAdjointCircuit cs → WellFormedAdjointCircuit (R.compile port cs)) := by
  have hp : -Complex.I ∈ unitary ℂ := by constructor <;> simp
  have hV (j : Fin L) : taylorTerms R.matrix j ∈ unitaryGroup (Fin N) ℂ :=
    Unitary.smul_mem_of_mem hp (R.matrix_unitary j)
  exact R.compileAt_correct (selectLayout port) _ (selStepUni K L (Fin N) _ hV port)
    (R.portWord_clean port) cs

/-- The controlled terms selected in matrix product order, skipping inactive positions. -/
def activeTerms (R : Rows L N) (positions : List (Fin K))
    (om : (Fin K → Bool) × TTIdx K L) : List (Matrix (Fin N) (Fin N) ℂ) :=
  (positions.filter om.1).map (fun i => R.matrix (om.2 i))

private theorem active_product (R : Rows L N) (positions : List (Fin K))
    (om : (Fin K → Bool) × TTIdx K L) :
    positions.foldr (fun i P => (if om.1 i then taylorTerms R.matrix (om.2 i) else 1) * P) 1 =
      (-Complex.I) ^ (R.activeTerms positions om).length • (R.activeTerms positions om).prod := by
  induction positions with
  | nil => simp [activeTerms]
  | cons i is ih =>
    rw [List.foldr_cons, ih]
    cases h : om.1 i
    · simp [activeTerms, h]
    · simp [activeTerms, h, taylorTerms, smul_smul, pow_succ]

/-- Implement the routed SELECT of [BerryEtAl2015Taylor], p. 4, from one fixed
row table. The order may contain repetitions, and the controls need not be unary.
Each position costs two row queries, two routing swaps and two answer macros. -/
theorem routed_select (R : Rows L N) (port : Fin K) (positions : List (Fin K)) :
    let cs := R.compile port (routedSelect port positions)
    WellFormedAdjointCircuit cs ∧
    adjointQueryCount cs = 2 * positions.length ∧
    adjointGateCount cs = 4 * positions.length ∧
    evaluate (R.query port) cs * R.clean K = R.clean K *
      blockDiagonal (fun om : (Fin K → Bool) × TTIdx K L =>
        (-Complex.I) ^ (R.activeTerms positions om).length • (R.activeTerms positions om).prod) := by
  obtain ⟨h, hq, hg, hw⟩ := R.compile_correct port (routedSelect port positions)
  obtain ⟨_, cq, cg⟩ := routed_select_semantics (taylorTerms R.matrix) port positions
  refine ⟨hw (routed_select_well_formed port positions), hq.trans (by rw [cq]),
    hg.trans (by rw [cg, cq]; omega), h.trans ?_⟩
  rw [routed_select_blocks]
  simp_rw [R.active_product]

/-- Every amplitude of an arbitrary input superposition follows the ordered
product at its own control bits and labels. Every nonblank output amplitude vanishes. -/
theorem routed_apply (R : Rows L N) (port : Fin K) (positions : List (Fin K))
    (ψ : TTWs K L (Fin N) → ℂ) (i : Fin N) (om : (Fin K → Bool) × TTIdx K L) (a : R.Answer) :
    let cs := R.compile port (routedSelect port positions)
    let terms := R.activeTerms positions om
    (evaluate (R.query port) cs *ᵥ (R.clean K *ᵥ ψ)) ((i, om), a) =
      if a = none then (-Complex.I) ^ terms.length * (terms.prod *ᵥ fun k => ψ (k, om)) i
      else 0 := by
  dsimp only
  rw [Matrix.mulVec_mulVec, (R.routed_select port positions).2.2.2, ← Matrix.mulVec_mulVec,
    R.clean_apply]
  simp [Matrix.blockDiagonal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul,
    Finset.mul_sum, mul_assoc]

/-- In the public SELECT convention, the reversed routing list realizes exactly
`taylorSelect` on arbitrary superpositions with the answer returned to blank. -/
theorem taylor_select (R : Rows L N) (port : Fin K) :
    let cs := R.compile port (routedSelect port (List.finRange K).reverse)
    WellFormedAdjointCircuit cs ∧
    adjointQueryCount cs = 2 * K ∧ adjointGateCount cs = 4 * K ∧
    ∀ ψ : TTWs K L (Fin N) → ℂ,
      evaluate (R.query port) cs *ᵥ (R.clean K *ᵥ ψ) =
        R.clean K *ᵥ (taylorSelect K L (Fin N) (taylorTerms R.matrix) *ᵥ ψ) := by
  obtain ⟨hw, hq, hg, _⟩ := R.routed_select port (List.finRange K).reverse
  refine ⟨hw, by simpa using hq, by simpa using hg, fun ψ => ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (R.compile_correct port _).1,
    routed_select_eq_public_select]

/-- The source-order PREPARE–SELECT–unprepare amplification word reuses the same
clean register across its three bodies, including the middle adjoint. Here PREPARE,
its adjoint, and the three fixed reflection or sign operations count as macros. -/
theorem routed_oaa (R : Rows L N) (port : Fin K)
    (B P : Matrix (TTWs K L (Fin N)) (TTWs K L (Fin N)) ℂ)
    (hB : B ∈ unitaryGroup (TTWs K L (Fin N)) ℂ) (hP : IsStarProjection P) :
    let cs := R.compile port (routedTaylorOAA port B P)
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 6 * K ∧
    adjointGateCount cs = 12 * K + 9 ∧
    evaluate (R.query port) cs * R.clean K = R.clean K *
      ObliviousAmplitudeAmplification P
        (Bᴴ * ((List.finRange K).foldr
          (fun i M => selStep K L (Fin N) (taylorTerms R.matrix) i * M) 1) * B) := by
  obtain ⟨h, hq, hg, hw⟩ := R.compile_correct port (routedTaylorOAA port B P)
  obtain ⟨ho, hqo, hgo⟩ := routed_taylor_oaa_semantics R.matrix port B P
  have hB' : Bᴴ ∈ unitaryGroup (TTWs K L (Fin N)) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hB
  have hbody : WellFormedAdjointCircuit (routedTaylorBody port B) := by
    simpa [routedTaylorBody, WellFormedAdjointCircuit.gate_cons_iff,
      WellFormedAdjointCircuit.nil, hB, hB'] using
      (routed_select_well_formed (Sys := Fin N) (L := L) port (List.finRange K)).append
        (show WellFormedAdjointCircuit [.gate B] from by simp [hB])
  refine ⟨hw ?_, hq.trans (by rw [hqo]; omega), hg.trans (by rw [hqo, hgo]; omega),
    h.trans (by rw [ho])⟩
  exact (substitute_adjoint_evaluate_cost (selStep K L (Fin N) (taylorTerms R.matrix) port)
    (routedTaylorBody port B) (sourceDiscardOAAWord P)).2.2.2 hbody
      (source_discard_oaa_wellFormed P hP)

end Rows

/-- The equal-weight decomposition below Eq. (25) of [BerryEtAl2015Taylor], p. 4,
supplies the same terms to the approximation, scaled time, and public SELECT.
The cost is relative to unconditional queries to their row table at one fixed port. -/
theorem sparse_row_select {d : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {M t ε : ℝ}
    (hH : H.IsHermitian) (hd : 0 < d) (hs : ColSparse d H) (hb : ∀ i j, ‖H i j‖ ≤ M)
    (ht : 0 < t) (hε : 0 < ε) (hx : 1 ≤ (d : ℝ) ^ 2 * M * t / ε) :
    let γ := ε / (4 * t)
    ∃ (L : ℕ) (R : Rows L N),
      let G := ∑ j, (γ : ℂ) • R.matrix j
      let T := t * ∑ _j : Fin L, γ
      0 < L ∧
      (∀ j, OneSparse (R.matrix j) ∧ (R.matrix j).IsHermitian ∧
        R.matrix j * R.matrix j = 1 ∧ R.matrix j ∈ unitaryGroup (Fin N) ℂ) ∧
      G.IsHermitian ∧ ‖G - H‖ ≤ γ ∧
      ‖HamiltonianEvolution G t - HamiltonianEvolution H t‖ ≤ ε / 4 ∧
      L * γ ≤ 8 * (d : ℝ) ^ 2 * M ∧ T = t * (L * γ) ∧ T ≤ 8 * (d : ℝ) ^ 2 * M * t ∧
      (L : ℝ) = 4 * T / ε ∧ (L : ℝ) ≤ 32 * ((d : ℝ) ^ 2 * M * t / ε) ∧
      (4 * d * M * t ≤ ε → L = 2 ∧ G = 0) ∧
      ∀ (K : ℕ) (port : Fin K),
        let cs := R.compile port (routedSelect port (List.finRange K).reverse)
        WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 2 * K ∧
        adjointGateCount cs = 4 * K ∧
        ∀ ψ : TTWs K L (Fin N) → ℂ,
          evaluate (R.query port) cs *ᵥ (R.clean K *ᵥ ψ) =
            R.clean K *ᵥ (taylorSelect K L (Fin N) (taylorTerms R.matrix) *ᵥ ψ) := by
  intro γ
  obtain ⟨L, V, hL, hV, hG, ha, he, hm, htγ, hT, hLeq, hLbound, hz⟩ :=
    sparse_equal_weight_decomposition hH hd hs hb ht hε hx
  obtain ⟨R, rfl⟩ := rows_of_terms V (fun j => (hV j).1) (fun j => (hV j).2.1)
    (fun j => (hV j).2.2.1)
  exact ⟨L, R, hL, hV, hG, ha, he, hm, htγ, hT, hLeq, hLbound, hz, fun _ port =>
    R.taylor_select port⟩

end Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.PhasedSelect
