/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Success mass and classical Newton readout

[QNewtonXue21], Eqs. (18), (20), (21), and (22), in
[arXiv:2109.08470v1](https://arxiv.org/abs/2109.08470v1).
The success event is one branch of a normalized complex amplitude vector.
The classical iterate lies in real Euclidean space, and the Jacobian error
is measured in the induced Euclidean operator norm. The scale in Eq. (20)
recovers the norm of the unscaled Newton step. The perturbation estimate
assumes a coordinatewise readout guarantee and an exact solve with the
approximate Jacobian. The update count assumes a bound on the number of
outputs depending on each changed coordinate. Solver construction, tomography
sampling, finite-difference truncation, and convergence are outside this model.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.QNewtonXue21.MainResults

open scoped BigOperators

/-- If a normalized solver output has success amplitudes `α⁻¹ A⁻¹ b`,
the Born probability of the success flag is the inverse-solution Euclidean
norm squared divided by `α²`. For a nonzero input it lies in `(0, 1]`. -/
theorem inverse_solution_success_mass {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι)
    (b : EuclideanSpace ℂ ι) (hb : b ≠ 0) (α : ℝ) (hα : 0 < α)
    (state : EuclideanSpace ℂ (ι ⊕ κ)) (hstate : ‖state‖ = 1)
    (hflag : ∀ i, state (Sum.inl i) = (α⁻¹ : ℝ) • A.symm b i) :
    (∑ i, ‖state (Sum.inl i)‖ ^ 2) = ‖A.symm b‖ ^ 2 / α ^ 2 ∧
      0 < ‖A.symm b‖ ^ 2 / α ^ 2 ∧ ‖A.symm b‖ ^ 2 / α ^ 2 ≤ 1 := by
  have hmass : (∑ i, ‖state (Sum.inl i)‖ ^ 2) = ‖A.symm b‖ ^ 2 / α ^ 2 := by
    calc
      (∑ i, ‖state (Sum.inl i)‖ ^ 2) = ∑ i, α⁻¹ ^ 2 * ‖A.symm b i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hflag, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), mul_pow]
      _ = _ := by
        rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, inv_pow, div_eq_mul_inv, mul_comm]
  have htotal := EuclideanSpace.norm_sq_eq state
  rw [hstate, one_pow, Fintype.sum_sum_type] at htotal
  have hsolution : A.symm b ≠ 0 := by
    intro h
    apply hb
    simpa using congrArg A h
  refine ⟨hmass, div_pos (pow_pos (norm_pos_iff.mpr hsolution) _) (pow_pos hα _), ?_⟩
  rw [← hmass, htotal]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- For a nonzero residual, solving the normalized system with Jacobian
scale `m > 0` gives a vector whose success mass determines the Euclidean
norm of the classical Newton step as in equation (20). The scale `m` may be
the entrywise maximum or a positive upper bound used in its place. -/
theorem newton_step_norm_from_success_mass {ι : Type*} [Fintype ι]
    (J : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (f z : EuclideanSpace ℝ ι) (hf : f ≠ 0)
    (m α : ℝ) (hm : 0 < m) (hα : 0 < α)
    (hsolve : m⁻¹ • J z = -(‖f‖⁻¹ • f)) :
    ‖J.symm f‖ = α * ‖f‖ * Real.sqrt (‖z‖ ^ 2 / α ^ 2) / m := by
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hz : J z = -(m / ‖f‖) • f := by
    have h := congrArg (fun v : EuclideanSpace ℝ ι => m • v) hsolve
    simpa [smul_smul, mul_inv_cancel₀ hm.ne', smul_neg, neg_smul, div_eq_mul_inv]
      using h
  have hstep : z = -(m / ‖f‖) • J.symm f := by
    simpa using congrArg J.symm hz
  have hnorm := congrArg norm hstep
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hm hfpos)] at hnorm
  rw [← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _) hα.le), hnorm]
  field_simp [hα.ne', hm.ne', hfpos.ne']

/-- Rescaling coordinatewise tomography error after an exact solve with
an approximate Jacobian yields a Euclidean error bound for the classical
update in equation (21). The bound separates readout error and Jacobian
perturbation, using operator norms on the Euclidean spaces. -/
theorem newton_update_error_le {ι : Type*} [Fintype ι]
    (J : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (Jhat : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (x f step readout : EuclideanSpace ℝ ι) (hstep : step ≠ 0)
    (hsolve : Jhat step = -f) (ε : ℝ) (hε : 0 ≤ ε)
    (hread : ∀ i, ‖(readout - ‖step‖⁻¹ • step) i‖ ≤ ε) :
    ‖(x + ‖step‖ • readout) - (x - J.symm f)‖ ≤
      ‖step‖ * (Real.sqrt (Fintype.card ι) * ε +
        ‖J.symm.toContinuousLinearMap‖ * ‖J.toContinuousLinearMap - Jhat‖) := by
  let error := readout - ‖step‖⁻¹ • step
  have hnorm : ‖error‖ ≤ Real.sqrt (Fintype.card ι) * ε := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε)).1
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i, ‖error i‖ ^ 2 ≤ ∑ _ : ι, ε ^ 2 :=
        Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hε).2 (hread i)
      _ = _ := by simp
  have hscale : ‖step‖ • error = ‖step‖ • readout - step := by
    simp [error, smul_sub, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hstep)]
  have hresidual :
      J.symm ((J.toContinuousLinearMap - Jhat) step) = step + J.symm f := by
    simp [hsolve, sub_neg_eq_add]
  have hperturb : ‖step + J.symm f‖ ≤
      ‖J.symm.toContinuousLinearMap‖ * (‖J.toContinuousLinearMap - Jhat‖ * ‖step‖) := by
    rw [← hresidual]
    exact (J.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((J.toContinuousLinearMap - Jhat).le_opNorm step)
        (norm_nonneg _))
  have hsplit : (x + ‖step‖ • readout) - (x - J.symm f) =
      ‖step‖ • error + (step + J.symm f) := by rw [hscale]; abel
  rw [hsplit]
  calc
    _ ≤ ‖‖step‖ • error‖ + ‖step + J.symm f‖ := norm_add_le _ _
    _ ≤ ‖step‖ * (Real.sqrt (Fintype.card ι) * ε) +
        ‖J.symm.toContinuousLinearMap‖ * (‖J.toContinuousLinearMap - Jhat‖ * ‖step‖) := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg step)]
      exact add_le_add (mul_le_mul_of_nonneg_left hnorm (norm_nonneg step)) hperturb
    _ = _ := by ring

open scoped Classical in
/-- If each input coordinate influences at most `d` outputs, changing at
most `K` coordinates can change at most `d * K` output values. The
incidence hypothesis is column sparsity in the dependency relation. -/
theorem changed_outputs_card_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (F : (ι → ℝ) → κ → ℝ) (affected : ι → Finset κ) (d K : ℕ)
    (hdegree : ∀ i, (affected i).card ≤ d)
    (hdepends : ∀ (u v : ι → ℝ) j,
      (∀ i, j ∈ affected i → u i = v i) → F u j = F v j)
    (u v : ι → ℝ)
    (hchanges : ((Finset.univ : Finset ι).filter fun i => u i ≠ v i).card ≤ K) :
    ((Finset.univ : Finset κ).filter fun j => F u j ≠ F v j).card ≤ d * K := by
  classical
  let changed := (Finset.univ : Finset ι).filter fun i => u i ≠ v i
  have hsubset :
      (Finset.univ.filter fun j => F u j ≠ F v j) ⊆ changed.biUnion affected := by
    intro j hj
    by_contra h
    refine (Finset.mem_filter.mp hj).2 (hdepends u v j fun i hi => ?_)
    by_contra hne
    exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hi⟩)
  calc
    _ ≤ (changed.biUnion affected).card := Finset.card_le_card hsubset
    _ ≤ ∑ i ∈ changed, (affected i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ changed, d := Finset.sum_le_sum fun i _ => hdegree i
    _ = d * changed.card := by simp [Nat.mul_comm]
    _ ≤ d * K := Nat.mul_le_mul_left d hchanges

end Qatlib.Papers.QNewtonXue21.MainResults
