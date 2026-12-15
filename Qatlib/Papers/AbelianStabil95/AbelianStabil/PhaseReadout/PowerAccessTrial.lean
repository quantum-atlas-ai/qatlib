/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.MultiscaleBisection
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.RepeatedReadout
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.BranchUnitary.Defs

@[expose] public section

/-!
# A Hadamard trial with the source power oracle

[Kitaev1995], Lemma 10 and equation (20). A CNOT copies the Hadamard control
into the selected bit of a zero exponent register. One call to the source
power oracle acts on the data. A second CNOT restores the exponent register
to zero. A quarter-phase gate gives the sine trial.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The trial basis consists of the original exponent register, data, and one
Hadamard control bit. -/
abbrev PowerTrialIndex (I : Type) (l : ℕ) := (Fin (bisectRange l + 1) × I) × Bool

/-- Toggles the exponent bit indexed by `j` when the Hadamard control is true.
The exponent is stored in its binary basis. -/
def controlledExponentToggle {I : Type} (l : ℕ) (j : Fin l) (p : PowerTrialIndex I l) :
    PowerTrialIndex I l :=
  if p.2 then
    ((⟨p.1.1.val ^^^ 2^j.val, by
        have ha : p.1.1.val < 2 ^ l := lt_of_lt_of_eq p.1.1.isLt (bisectRange_succ l)
        exact lt_of_lt_of_eq (Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by decide) j.isLt))
          (bisectRange_succ l).symm⟩, p.1.2), p.2)
  else p

/-- The controlled exponent toggle is its own inverse, as a CNOT. -/
theorem controlled_exponent_toggle_involutive {I : Type} (l : ℕ) (j : Fin l) :
    Function.Involutive (controlledExponentToggle (I := I) l j) := by
  rintro ⟨⟨a, i⟩, b⟩
  cases b
  · rfl
  · simp [controlledExponentToggle, Nat.xor_assoc]

/-- The ordinary CNOT between the Hadamard control and exponent bit `j`. -/
def exponentCnot (I : Type) [DecidableEq I] (l : ℕ) (j : Fin l) :
    Matrix (PowerTrialIndex I l) (PowerTrialIndex I l) ℂ :=
  ((controlled_exponent_toggle_involutive (I := I) l j).toPerm).permMatrix ℂ

/-- The original power oracle on exponent and data, leaving the Hadamard bit
alone. -/
def powerTrialOracle {I : Type} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ) (l : ℕ) :
    Matrix (PowerTrialIndex I l) (PowerTrialIndex I l) ℂ :=
  LiftGate (powerAccess U (bisectRange l))

/-- The state on data and control with the exponent register initialized at
the address zero. -/
def cleanExponentState {I : Type} (l : ℕ) (ψ : QState (I × Bool)) :
    QState (PowerTrialIndex I l) :=
  fun p => if p.1.1 = 0 then ψ (p.1.2, p.2) else 0

/-- The gate applying a Boolean control operation and leaving the exponent and
data registers fixed. -/
def controlTrialGate {I : Type} [DecidableEq I] (l : ℕ) (G : Matrix Bool Bool ℂ) :
    Matrix (PowerTrialIndex I l) (PowerTrialIndex I l) ℂ :=
  TensorGate (1 : Matrix (Fin (bisectRange l + 1) × I) _ ℂ) G

/-- Each fiber of the source power oracle applies the power at its address. -/
private theorem power_trial_oracle_apply {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (l : ℕ) (v : QState (PowerTrialIndex I l))
    (a : Fin (bisectRange l + 1)) (i : I) (b : Bool) :
    ApplyGate (powerTrialOracle U l) v ((a, i), b) =
      ∑ i', (U ^ a.val) i i' * v ((a, i'), b) := by
  simp only [powerTrialOracle, LiftGate, ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    tensorGate_apply, powerAccess, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro i' _
    cases b <;> simp
  · intro a' _ ha'
    simp [Ne.symm ha']
  · simp

/-- A Boolean gate acts on the Boolean fiber of the trial state. -/
private theorem control_trial_gate_apply {I : Type} [Fintype I] [DecidableEq I]
    (l : ℕ) (G : Matrix Bool Bool ℂ) (v : QState (PowerTrialIndex I l))
    (a : Fin (bisectRange l + 1)) (i : I) (b : Bool) :
    ApplyGate (controlTrialGate l G) v ((a, i), b) =
      ∑ b', G b b' * v ((a, i), b') := by
  simp only [controlTrialGate, ApplyGate, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [tensorGate_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (a, i)]
  · simp
  · intro a' _ ha'
    simp [Ne.symm ha']
  · simp

/-- The logical controlled gate applies a power in the true fiber. -/
private theorem logical_controlled_apply {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (v : QState (I × Bool)) (i : I) (b : Bool) :
    ApplyGate (eigenphaseControlledGate I U) v (i,b) =
      ∑ i', (if b then U else 1) i i' * v (i', b) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    eigenphaseControlledGate, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i' _
  cases b <;> simp

/-- A control-only gate leaves the clean exponent register untouched. -/
private theorem control_trial_gate_clean {I : Type} [Fintype I] [DecidableEq I]
    (l : ℕ) (G : Matrix Bool Bool ℂ) (v : QState (I × Bool)) :
    ApplyGate (controlTrialGate l G) (cleanExponentState l v) =
      cleanExponentState l (ApplyGate (TensorGate (1 : Matrix I I ℂ) G) v) := by
  funext p
  rcases p with ⟨⟨a, i⟩, b⟩
  rw [control_trial_gate_apply]
  by_cases ha : a = 0
  · simp only [cleanExponentState, ha, ite_true]
    simp only [ApplyGate, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [tensorGate_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [Ne.symm hi']
    · simp
  · simp [cleanExponentState, ha]

/-- One source oracle call between the two CNOTs implements the desired
controlled dyadic power and restores the clean exponent register. -/
theorem controlled_dyadic_power_one_access {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (l : ℕ) (j : Fin l) (v : QState (I × Bool)) :
    ApplyGate (exponentCnot I l j)
      (ApplyGate (powerTrialOracle U l)
        (ApplyGate (exponentCnot I l j) (cleanExponentState l v))) =
      cleanExponentState l (ApplyGate (eigenphaseControlledGate I (U ^ (2 ^ j.val))) v) := by
  have hcnot (w : QState (PowerTrialIndex I l)) (p : PowerTrialIndex I l) :
      ApplyGate (exponentCnot I l j) w p = w (controlledExponentToggle l j p) := by
    unfold exponentCnot ApplyGate
    rw [Matrix.permMatrix_mulVec]
    rfl
  funext p
  rcases p with ⟨⟨a,i⟩,b⟩
  rw [hcnot]
  cases b
  · change ApplyGate (powerTrialOracle U l) _ ((a,i),false) = _
    rw [power_trial_oracle_apply]
    simp only [hcnot]
    by_cases ha : a = 0
    · subst a
      simp [controlledExponentToggle, cleanExponentState, logical_controlled_apply]
    · simp [controlledExponentToggle, cleanExponentState, ha]
  · let a' : Fin (bisectRange l + 1) :=
      (controlledExponentToggle (I := I) l j ((a,i),true)).1.1
    change ApplyGate (powerTrialOracle U l) _ ((a',i),true) = _
    rw [power_trial_oracle_apply]
    simp only [hcnot]
    have he (i' : I) : controlledExponentToggle l j ((a',i'),true) = ((a,i'),true) := by
      have hh := controlled_exponent_toggle_involutive (I := I) l j ((a,i'),true)
      exact hh
    simp only [he, cleanExponentState]
    by_cases ha : a = 0
    · have haddress : a'.val = 2 ^ j.val := by simp [a', controlledExponentToggle, ha]
      simp [ha, haddress, logical_controlled_apply]
    · simp [ha]

/-- The ordinary phase gate that multiplies the true branch by `i`. -/
def trialQuarterPhase : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.I else 1

/-- A logical controlled gate followed by the quarter-phase gate implements
the controlled gate for the corresponding scalar multiple of its data gate. -/
private theorem quarter_phase_controlled {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (v : QState (I × Bool)) :
    ApplyGate (TensorGate (1 : Matrix I I ℂ) trialQuarterPhase)
      (ApplyGate (eigenphaseControlledGate I U) v) =
      ApplyGate (eigenphaseControlledGate I (Complex.I • U)) v := by
  funext p
  rcases p with ⟨i,b⟩
  rw [logical_controlled_apply]
  simp only [ApplyGate, Matrix.mulVec, dotProduct] at *
  rw [Fintype.sum_prod_type]
  simp only [tensorGate_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · cases b <;> simp [trialQuarterPhase, Matrix.diagonal_apply,
      eigenphaseControlledGate, Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]
  · intro i' _ hi'; simp [Ne.symm hi']
  · simp

/-- The gate word for one fresh-control trial. A sine trial includes an
ordinary quarter-phase gate immediately before the last Hadamard. -/
def powerTrialWord (I : Type) [DecidableEq I] (l : ℕ) (j : Fin l) (sine : Bool) :
    Circuit (PowerTrialIndex I l) :=
  [.gate (controlTrialGate l Hadamard), .gate (exponentCnot I l j), .query,
   .gate (exponentCnot I l j)] ++
    (if sine then [.gate (controlTrialGate l trialQuarterPhase)] else []) ++
    [.gate (controlTrialGate l Hadamard)]

/-- The word uses exactly one source power-access call, four ordinary gates
for a cosine trial, and five for a sine trial. -/
theorem power_trial_word_counts (I : Type) [DecidableEq I] (l : ℕ)
    (j : Fin l) (sine : Bool) :
    QueryCount (powerTrialWord I l j sine) = 1 ∧
      GateCount (powerTrialWord I l j sine) = (if sine then 5 else 4) := by
  cases sine <;> constructor <;> rfl

/-- For an eigenstate, the addressed trial matches the standard Hadamard
state at the dyadic phase and preserves the data state and zero address. -/
theorem power_trial_word_eigenstate {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (φ : ℝ) (l : ℕ) (j : Fin l) (sine : Bool)
    (hU : U *ᵥ ψ = eigenPhase φ • ψ) :
    Run (powerTrialOracle U l) (powerTrialWord I l j sine)
      (cleanExponentState l (TensorState ψ (Ket false))) =
    cleanExponentState l (TensorState ψ (hadamardTestBitState
      (eigenPhase ((2 : ℝ)^j.val * φ + if sine then 1 / 4 else 0)))) := by
  let V := U ^ (2 ^ j.val)
  let θ := (2 : ℝ)^j.val * φ
  have hV : V *ᵥ ψ = eigenPhase θ • ψ := by
    unfold V θ
    rw [pow_mul_eigenvector _ _ _ _ hU, eigenPhase_pow]
    norm_cast
  cases sine
  · simpa [powerTrialWord, Run, control_trial_gate_clean, controlled_dyadic_power_one_access,
      hadamardQueryWord, V, θ] using
      congrArg (cleanExponentState l) (hadamardQueryWord_eigenstate I V ψ θ hV).1
  · simpa [powerTrialWord, Run, control_trial_gate_clean, controlled_dyadic_power_one_access,
      quarter_phase_controlled, hadamardQueryWord, V, θ] using
      congrArg (cleanExponentState l) (iU_queryWord_eigenstate V ψ θ hV).1

/-- The addressed power oracle is unitary when its input gate is unitary. -/
theorem power_trial_oracle_unitary {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (l : ℕ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    powerTrialOracle U l ∈ Matrix.unitaryGroup (PowerTrialIndex I l) ℂ := by
  apply liftGate_unitary
  let A := Fin (bisectRange l + 1)
  let V : A → Matrix I I ℂ := fun a => U ^ a.val
  let M := Qatlib.Foundations.MatrixGeometry.BranchUnitary.controlled V
  let f := Matrix.reindexRingEquiv ℂ (Equiv.prodComm I A)
  have hm : M ∈ Matrix.unitaryGroup (I × A) ℂ :=
    Qatlib.Foundations.MatrixGeometry.BranchUnitary.controlled_unitary V
      (fun a => pow_mem hU a.val)
  have hmap : powerAccess U (bisectRange l) = f M := by
    ext p q
    rcases p with ⟨a,i⟩
    rcases q with ⟨b,j⟩
    rfl
  have hstar : (f M)ᴴ = f Mᴴ := by
    ext p q
    rfl
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [hmap, Matrix.star_eq_conjTranspose, hstar, ← map_mul]
  have h : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hm
  rw [h, map_one]

/-- The ordinary gates of the addressed trial word are unitary. -/
theorem power_trial_word_unitary (I : Type) [Fintype I] [DecidableEq I]
    (l : ℕ) (j : Fin l) (sine : Bool) : IsUnitaryCircuit (powerTrialWord I l j sine) := by
  have hh : controlTrialGate (I := I) l Hadamard ∈ Matrix.unitaryGroup (PowerTrialIndex I l) ℂ :=
    tensorGate_unitary (Submonoid.one_mem _) hadamard_unitary
  have hc : exponentCnot I l j ∈ Matrix.unitaryGroup (PowerTrialIndex I l) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    unfold exponentCnot
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  have hs : controlTrialGate (I := I) l trialQuarterPhase ∈
      Matrix.unitaryGroup (PowerTrialIndex I l) ℂ := by
    apply tensorGate_unitary (Submonoid.one_mem _)
    apply diagonal_mem_unitaryGroup
    intro b
    cases b <;> simp
  cases sine <;> simp [powerTrialWord, hh, hc, hs]

/-- At the bit level the address gate is precisely the source basis gate
`τ` on the chosen pair of wires. -/
theorem controlled_exponent_toggle_bit {I : Type} (l : ℕ) (j : Fin l)
    (p : PowerTrialIndex I l) (k : ℕ) :
    ((controlledExponentToggle l j p).1.1.val).testBit k =
      Bool.xor (p.1.1.val.testBit k) (p.2 && decide (j.val = k)) := by
  rcases p with ⟨⟨a,i⟩,b⟩
  cases b <;> simp [controlledExponentToggle, Nat.testBit_two_pow]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
