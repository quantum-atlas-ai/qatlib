/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Encoding
public import Qatlib.Concepts.CircuitExport.FourierBounds
public import Qatlib.Concepts.QftPreparation.LocalQFTImplementation

@[expose] public section

/-! The executable inverse Fourier module approximates Qatlib's exact positive-sign transform. -/

namespace Qatlib.Concepts.CircuitExport

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Concepts.SpectralFilter.PhaseReadout
open scoped Matrix.Norms.L2Operator Classical

/-- The corresponding exact gate in Qatlib's local Fourier implementation. -/
def FourierGate.ideal {n : Nat} : FourierGate n → LocalQFTGate n
  | .h i => .h i
  | .cp a c d => .cp a c (d+1) false
  | .swap a c => .swap a c

private theorem row_matches (n a : Nat) (ha : a < n) :
    (fourierRow n a ha).map FourierGate.ideal = localQFTRow n a ha := by
  simp only [fourierRow, localQFTRow, List.map_cons, FourierGate.ideal, List.map_pmap]

private theorem rows_match (n k : Nat) : (fourierRows n k).map FourierGate.ideal = localQFTRows n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : k < n <;> simp [fourierRows, localQFTRows, h, ih, row_matches]

private theorem swaps_match (n k : Nat) : (fourierSwaps n k).map FourierGate.ideal = localQFTSwapPrefix n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : k+1 ≤ n/2 <;> simp [fourierSwaps, localQFTSwapPrefix, h, ih, FourierGate.ideal]

/-- The ideal schedule is the proved public library QFT at every width. -/
theorem fourier_schedule (n : Nat) : (fourierWord n).map FourierGate.ideal = localQFT n := by
  simp [fourierWord, localQFT, localQFTSwaps, rows_match, swaps_match]

private theorem h_exact {n : Nat} {slots : List Slot} (inputs : Bindings slots) (i : Fin n) :
    (Circuit.h (View.single i)).matrix inputs = localGateMatrix (.h i) := by
  ext row col
  have outside (k : Fin n) : k ∉ Set.range (View.single i) ↔ k ≠ i := by simp [eq_comm]
  simp only [Circuit.matrix, View.place, outside, localGateMatrix_h, HadamardN,
    Matrix.of_apply, Fin.prod_univ_one, Function.comp_apply, View.single_apply]

private theorem phase_exact {n : Nat} {slots : List Slot} (inputs : Bindings slots) (i : Fin n) (a : Rat) :
    (Circuit.phase a (View.single i)).matrix inputs =
      Matrix.diagonal (fun x : Reg n => if x i then phaseValue a else 1) := by
  ext row col
  have outside (k : Fin n) : k ∉ Set.range (View.single i) ↔ k ≠ i := by simp [eq_comm]
  by_cases eq : row = col
  · subst col
    simp [Circuit.matrix, View.place, tensorPower]
  · by_cases spectators : ∀ k, k ≠ i → row k = col k
    · have ne : row i ≠ col i := fun atWire => eq (funext fun k => by
        by_cases same : k = i
        · simpa [same] using atWire
        · exact spectators k same)
      simp only [Circuit.matrix, View.place, outside, ite_eq_left spectators, tensorPower,
        Matrix.of_apply, Fin.prod_univ_one, Function.comp_apply, View.single_apply]
      rw [Matrix.diagonal_apply_ne _ ne, Matrix.diagonal_apply_ne _ eq]
    · simp only [Circuit.matrix, View.place, outside, ite_eq_right spectators, Matrix.diagonal_apply_ne _ eq]

/-- Compiled controlled phases use the declared decimal angle on the active basis sector. -/
theorem phase_pair_matrix {n : Nat} {slots : List Slot} (inputs : Bindings slots) (i j : Fin n)
    (angle : Rat) :
    (whenSet j (.phase angle (View.single i))).matrix inputs =
      diagonal (fun x : Reg n => if x i && x j then phaseValue angle else 1) := by
  rw [whenSet, Circuit.matrix, phase_exact]
  ext row col
  by_cases eq : row = col
  · subst col
    cases hi : row i <;> cases hj : row j <;> simp [controlled, single_active, hi, hj]
  · simp [controlled, Matrix.one_apply, eq]

private theorem swap_exact {n : Nat} {slots : List Slot} (inputs : Bindings slots) (i j : Fin n) :
    ((FourierGate.swap i j).emit).matrix inputs = localGateMatrix (.swap i j) := by
  by_cases h : i = j
  · subst j
    ext row col
    simp [FourierGate.emit, Circuit.matrix, localGateMatrix, permMatrix, Matrix.one_apply]
  · simp only [FourierGate.emit, ite_eq_right h, exchange_matrix inputs i j h]
    rfl

/-- The local operator error is zero on exact gates and bounded on each compiled rotation. -/
theorem fourier_gate_error {n : Nat} {slots : List Slot} (inputs : Bindings slots) (g : FourierGate n) :
    ‖g.emit.matrix inputs - localGateMatrix g.ideal‖ ≤
      (match g with | .cp .. => (2 : ℝ)/1000000 | _ => 0) := by
  cases g with
  | h i => simp [FourierGate.emit, FourierGate.ideal, h_exact]
  | swap i j => simp [swap_exact, FourierGate.ideal]
  | cp a c d =>
    rw [FourierGate.emit, phase_pair_matrix]
    have angle : dyadicPhaseAngle (d+1) false = Real.pi / (2 : ℝ)^d := by
      simp [dyadicPhaseAngle, pow_succ]
      ring
    have tower : (((fourierAngle d : ℝ) : ℂ)) = (fourierAngle d : ℂ) := by norm_cast
    simpa only [FourierGate.ideal, localGateMatrix, angle, phaseValue, tower] using
      diagonal_fourier_error a c d

/-- Every rounded Fourier gate remains exactly unitary. -/
theorem fourier_gate_unitary {n : Nat} {slots : List Slot} (inputs : Bindings slots) (g : FourierGate n) :
    g.emit.matrix inputs ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  cases g with
  | h i => exact (h_exact inputs i).symm ▸ localGateMatrix_h_unitary n i
  | swap i j => exact (swap_exact inputs i j).symm ▸ localGateMatrix_swap_unitary n i j
  | cp i j d =>
    rw [FourierGate.emit, phase_pair_matrix, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    simp only [Pi.star_apply]
    by_cases active : x i && x j
    · simp only [ite_eq_left active]
      change (starRingEnd ℂ) (phaseValue _) * phaseValue _ = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      simp [phaseValue, Complex.norm_exp_mul_I]
    · simp only [ite_eq_right active, star_one, mul_one]

private def phaseCount {n : Nat} (g : FourierGate n) : Bool :=
  match g with | .cp .. => true | _ => false

private theorem gate_cost {n : Nat} {slots : List Slot} (inputs : Bindings slots) (g : FourierGate n) :
    ‖g.emit.matrix inputs - localGateMatrix g.ideal‖ ≤
      (if phaseCount g then (2 : ℝ)/1000000 else 0) := by
  cases g <;> exact fourier_gate_error inputs _

private theorem word_error {n : Nat} {slots : List Slot} (inputs : Bindings slots) (gs : List (FourierGate n)) :
    ‖(Circuit.ofList (gs.map FourierGate.emit)).matrix inputs - localProgramMatrix (gs.map FourierGate.ideal)‖
      ≤ (gs.countP phaseCount : ℝ) * (2 / 1000000) := by
  induction gs with
  | nil => simp [Circuit.ofList, Circuit.matrix]
  | cons g tail ih =>
    let physical := (Circuit.ofList (tail.map FourierGate.emit)).matrix inputs
    let approx := g.emit.matrix inputs
    let idealTail := localProgramMatrix (tail.map FourierGate.ideal)
    let ideal := localGateMatrix g.ideal
    have contraction : ‖approx‖ ≤ 1 := l2_norm_unitary_le_one (fourier_gate_unitary inputs g)
    have tail_unitary : ∀ w : List (LocalQFTGate n), localProgramMatrix w ∈ Matrix.unitaryGroup (Reg n) ℂ := by
      intro w
      induction w with
      | nil => exact (Matrix.unitaryGroup _ ℂ).one_mem
      | cons h t unit => exact (Matrix.unitaryGroup _ ℂ).mul_mem unit (localGateMatrix_unitary h)
    have bound := (l2_norm_mul_sub_mul_le physical approx idealTail ideal).trans
      (add_le_add (mul_le_of_le_one_right (norm_nonneg _) contraction)
        (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one (tail_unitary _))))
    change ‖physical * approx - idealTail * ideal‖ ≤ _
    apply bound.trans
    apply (add_le_add ih (gate_cost inputs g)).trans
    cases h : phaseCount g <;> simp [h]
    ring_nf
    norm_num

private theorem count_matches {n : Nat} (gs : List (FourierGate n)) :
    (gs.map FourierGate.ideal).countP (fun g => match g with | .cp .. => true | _ => false) =
      gs.countP phaseCount := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [List.countP_cons, FourierGate.ideal, phaseCount, ih]

/-- Operator-norm error against the public QFT theorem, for every input and every register width. -/
theorem fourier_error {slots : List Slot} (inputs : Bindings slots) (n : Nat) :
    ‖(fourierCircuit slots n).matrix inputs -
      relabelGate (bitVecEquiv n).symm (QFTMatrix (2^n))‖ ≤
      ((n * (n - 1) / 2 : Nat) : ℝ) * (2 / 1000000) := by
  have cost := count_matches (fourierWord n)
  rw [fourier_schedule] at cost
  have count : (fourierWord n).countP phaseCount = n * (n - 1) / 2 := by
    rw [← cost]
    convert (localQFT_class_counts n).2.1 using 2
    funext gate
    cases gate <;> rfl
  have h := word_error inputs (fourierWord n)
  rw [fourier_schedule, (localQFT_exact_positive_matrix n).1, count] at h
  exact h

/-- The inverse module called by phase estimation has the same error bound as the forward QFT. -/
theorem inverse_fourier_error {slots : List Slot} (inputs : Bindings slots) (n : Nat) :
    ‖(fourierCircuit slots n).adjoint.matrix inputs -
      (relabelGate (bitVecEquiv n).symm (QFTMatrix (2^n)))ᴴ‖ ≤
      ((n * (n - 1) / 2 : Nat) : ℝ) * (2 / 1000000) := by
  rw [Circuit.matrix, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  exact fourier_error inputs n

end Qatlib.Concepts.CircuitExport
