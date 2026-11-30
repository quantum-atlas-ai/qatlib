/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QNewtonXue21.MainResults.NewtonStepReadout
import Mathlib.Tactic.NormNum

/-!
# Newton step readout regression

The consumer exercises a success and failure branch with nonzero amplitudes,
distinct classical and normalized step lengths, a perturbed Jacobian, and a
sparse dependency relation with a changed output.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.NewtonStepReadoutRegression

open Qatlib.Papers.QNewtonXue21.MainResults
open scoped BigOperators

/-- A success amplitude of `3/5` and a failure amplitude of `4/5` yield
success probability `9/25` for the identity linear system. -/
theorem success_mass_with_failure :
    let ψ : EuclideanSpace ℂ (Unit ⊕ Unit) :=
      WithLp.toLp 2 (Sum.elim (fun _ => Complex.ofReal (3 / 5))
        (fun _ => Complex.ofReal (4 / 5)))
    (∑ i : Unit, ‖ψ (Sum.inl i)‖ ^ 2) = 9 / 25 := by
  intro ψ
  let b : EuclideanSpace ℂ Unit := WithLp.toLp 2 fun _ => 1
  have hb : b ≠ 0 := by
    intro h
    have hzero := congrArg (fun v : EuclideanSpace ℂ Unit => v ()) h
    norm_num [b] at hzero
  have hψ : ‖ψ‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg ψ) zero_le_one).1
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    norm_num [ψ, Complex.norm_real, Real.norm_eq_abs]
  have hflag : ∀ i, ψ (Sum.inl i) = ((5 / 3 : ℝ)⁻¹ : ℝ) • b i := by
    intro i
    change Complex.ofReal (3 / 5) = ((5 / 3 : ℝ)⁻¹ : ℝ) • (1 : ℂ)
    rw [Complex.real_smul, mul_one]
    congr 1
    norm_num
  have hnorm : ‖b‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg b) zero_le_one).1
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [b]
  have h := (inverse_solution_success_mass (ContinuousLinearEquiv.refl ℂ _) b hb
    (5 / 3) (by norm_num) ψ hψ (by simpa using hflag)).1
  rw [h]
  norm_num [hnorm]

/-- A residual of three with Jacobian one and scaling two yields a
normalized-system solution of length two and a classical step of length three. -/
theorem distinct_normalized_and_classical_lengths :
    (3 : ℝ) = 2 * 3 * Real.sqrt (2 ^ 2 / 2 ^ 2) / 2 := by
  let f : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ => 3
  let z : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ => -2
  have hf : ‖f‖ = 3 := by
    apply (sq_eq_sq₀ (norm_nonneg f) (by norm_num)).1
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [f]
  have hz : ‖z‖ = 2 := by
    apply (sq_eq_sq₀ (norm_nonneg z) (by norm_num)).1
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [z]
  have hfne : f ≠ 0 := norm_pos_iff.mp (by rw [hf]; norm_num)
  have hs := newton_step_norm_from_success_mass (ContinuousLinearEquiv.refl ℝ _) f z hfne
    2 2 (by norm_num) (by norm_num) (by
      apply PiLp.ext
      intro i
      rw [hf]
      change (2 : ℝ)⁻¹ * (-2) = -(3⁻¹ * 3)
      norm_num)
  simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, hf, hz] at hs
  exact hs

/-- The approximate Jacobian doubles the exact Jacobian and halves the
step length. The regression uses a nonzero initial iterate and the exact
direction of the approximate step. -/
theorem perturbed_jacobian_update :
    let V := EuclideanSpace ℝ Unit
    let J := ContinuousLinearEquiv.refl ℝ V
    let Jhat : V →L[ℝ] V := (2 : ℝ) • J.toContinuousLinearMap
    let v : ℝ → V := fun a => WithLp.toLp 2 fun _ => a
    ‖(v 1 + ‖v (-3)‖ • v (-1)) - (v 1 - J.symm (v 6))‖ ≤
      ‖v (-3)‖ * (‖J.symm.toContinuousLinearMap‖ * ‖J.toContinuousLinearMap - Jhat‖) := by
  intro V J Jhat v
  have hstep : ‖v (-3)‖ = 3 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [v]
  have hne : v (-3) ≠ 0 := norm_pos_iff.mp (by rw [hstep]; norm_num)
  have hsolve : Jhat (v (-3)) = -(v 6) := by
    apply PiLp.ext
    intro i
    change (2 : ℝ) * (-3) = -6
    norm_num
  simpa only [mul_zero, zero_add] using
    newton_update_error_le J Jhat (v 1) (v 6) (v (-3)) (v (-1)) hne hsolve 0 (le_refl _) (by
      intro i
      rw [hstep]
      change ‖(-1 : ℝ) - 3⁻¹ * (-3)‖ ≤ 0
      norm_num [Real.norm_eq_abs])

open scoped Classical in
/-- Changing one of two coordinates in an entrywise square changes at
most one output, and its value at the changed coordinate does differ. -/
theorem one_changed_output :
    let u : Bool → ℝ := fun i => if i then 2 else 1
    let v : Bool → ℝ := fun i => if i then 3 else 1
    let F : (Bool → ℝ) → Bool → ℝ := fun w i => (w i) ^ 2
    ((Finset.univ : Finset Bool).filter fun j => F u j ≠ F v j).card ≤ 1 ∧
      F u true ≠ F v true := by
  intro u v F
  classical
  have hchanges : (Finset.univ.filter fun i => u i ≠ v i) = {true} := by
    ext i
    cases i <;> norm_num [u, v]
  refine ⟨?_, by norm_num [F, u, v]⟩
  simpa using changed_outputs_card_le F (fun i => {i}) 1 1 (by simp)
    (by
      intro a b j h
      change (a j) ^ 2 = (b j) ^ 2
      rw [h j (by simp)]) u v (by simp [hchanges])

#print axioms inverse_solution_success_mass
#print axioms newton_step_norm_from_success_mass
#print axioms newton_update_error_le
#print axioms changed_outputs_card_le

end QatlibTests.NewtonStepReadoutRegression
