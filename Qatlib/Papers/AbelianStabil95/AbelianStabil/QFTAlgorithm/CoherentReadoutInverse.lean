/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CoherentTrialReadout
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.Assembly.MeasurementConjugation

@[expose] public section

/-!
# Inverting the coherent trial readout

[Kitaev1995], Section 5, Equations (23) and (25). The
record-controlled permutation and the bank are unitary.
On a matched pair of ideal input and output states, the
adjoint transfers the forward error exactly.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The record-conditioned label matrix is an exact reversible permutation. -/
theorem record_label_copy_unitary {R A : Type} [Fintype R] [DecidableEq R]
    [AddGroup A] [Fintype A] [DecidableEq A] (label : R → A) :
    permMatrix (recordLabelPermutation label) ∈ Matrix.unitaryGroup (R × A) ℂ := by
  let p := recordLabelPermutation label
  have hp : (permMatrix p)ᴴ = permMatrix p.symm := by
    ext x y
    have he : y = p x ↔ x = p.symm y := by
      constructor
      · intro h
        exact (by simpa only [Equiv.symm_apply_apply] using congrArg p.symm h : p.symm y = x).symm
      · intro h
        exact (by simpa only [Equiv.apply_symm_apply] using congrArg p h : p x = y).symm
    simp [permMatrix, Matrix.conjTranspose_apply, he]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (permMatrix p)ᴴ * permMatrix p = 1
  rw [hp]
  exact Qatlib.Papers.AbelianStabil95.AbelianStabil.Assembly.permMatrix_symm_mul p

/-- Coherent recording, writing the label and reversing the
recording gives a unitary throughout the full register. -/
theorem coherent_trial_readout_unitary {E A : Type} [Fintype E] [DecidableEq E]
    [AddGroup A] [Fintype A] [DecidableEq A] {l s : ℕ}
    (U : Matrix E E ℂ) (hU : U ∈ Matrix.unitaryGroup E ℂ)
    (ts : List (TrialPosition l s)) (label : TrialBankIndex E l s → A) :
    coherentTrialReadoutMatrix U ts label ∈ Matrix.unitaryGroup (TrialBankIndex E l s × A) ℂ := by
  let B := TensorGate (coherentTrialBankMatrix U ts) (1 : Matrix A A ℂ)
  have hB : B ∈ Matrix.unitaryGroup (TrialBankIndex E l s × A) ℂ :=
    tensorGate_unitary (coherent_trial_bank_matrix_unitary U hU ts) (Submonoid.one_mem _)
  have hB' : Bᴴ ∈ Matrix.unitaryGroup (TrialBankIndex E l s × A) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hB
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hB' (record_label_copy_unitary label)) hB

/-- The inverse error on an ideal output is exactly the forward
error on the corresponding ideal input. This identity uses the
squared Hilbert norm on the coordinate states. -/
theorem coherent_readout_inverse_error_sq {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M ∈ Matrix.unitaryGroup I ℂ) (x y : QState I) :
    (∑ i, ‖(Mᴴ *ᵥ y) i - x i‖^2) = ∑ i, ‖(M *ᵥ x) i - y i‖^2 := by
  let δ := Mᴴ *ᵥ y - x
  have h : M*Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  have hδ : M *ᵥ δ = y - M *ᵥ x := by
    unfold δ
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  calc
    _ = ∑ i, Complex.normSq (δ i) := by simp [δ, Complex.normSq_eq_norm_sq]
    _ = ∑ i, Complex.normSq ((M *ᵥ δ) i) :=
      (sum_normSq_mulVec_of_mem_unitaryGroup hM δ).symm
    _ = _ := by simp [hδ, Complex.normSq_eq_norm_sq, norm_sub_rev]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
