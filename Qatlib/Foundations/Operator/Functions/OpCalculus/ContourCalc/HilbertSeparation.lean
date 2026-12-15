/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Functions.OpCalculus.ContourCalc.ResolventBound
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# Hilbert space resolvents from numerical-range separation

A positive distance from the numerical range gives lower bounds for the shifted
operator and its adjoint. Closedness and density of the range then give a
two-sided resolvent without any finite-dimensionality assumption. Two such
resolvents satisfy a uniform perturbation bound in operator norm.
-/

namespace Qatlib.Foundations.OpCalculus.ContourCalc

open ContinuousLinearMap Qatlib.Foundations.OpCalculus.ContourCalc
open scoped InnerProduct ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The numerical range of the adjoint is the complex conjugate of the numerical range. -/
theorem numerical_range_adjoint [CompleteSpace H] (A : H →L[ℂ] H) :
    numericalRange (A†) = conj '' numericalRange A := by
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [inner_conj_symm, ← adjoint_inner_right, hw]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by rw [inner_conj_symm, adjoint_inner_right]⟩

/-- Positive separation from the numerical range gives an inverse on the entire Hilbert
space, with norm bounded by the reciprocal of the separation. -/
theorem hilbert_resolvent_of_separation [CompleteSpace H]
    (A : H →L[ℂ] H) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ w ∈ numericalRange A, r ≤ ‖z - w‖) :
    ∃ R : H →L[ℂ] H, shiftedOperator A z * R = 1 ∧ R * shiftedOperator A z = 1 ∧
      ‖R‖ ≤ r⁻¹ := by
  let S := shiftedOperator A z
  have hS := shiftedOperator_lower_bound A z r hsep
  have hsep' : ∀ w ∈ numericalRange (A†), r ≤ ‖conj z - w‖ := by
    rw [numerical_range_adjoint]
    rintro _ ⟨w, hw, rfl⟩
    simpa only [← map_sub, Complex.norm_conj] using hsep w hw
  have hAdj : S† = shiftedOperator (A†) (conj z) := by
    simp only [S, shiftedOperator, map_sub, map_smulₛₗ, adjoint_id]
  have hS' : ∀ x, r * ‖x‖ ≤ ‖(S†) x‖ := by
    rw [hAdj]
    exact shiftedOperator_lower_bound (A†) (conj z) r hsep'
  have hker (T : H →L[ℂ] H) (hT : ∀ x, r * ‖x‖ ≤ ‖T x‖) : T.ker = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [Submodule.mem_bot, ← norm_eq_zero]
    have h := hT x
    rw [show T x = 0 from hx, norm_zero] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h hr) (norm_nonneg _)
  have hanti : AntilipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ S :=
    S.antilipschitz_of_bound fun x => by
      change ‖x‖ ≤ r⁻¹ * ‖S x‖
      rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
      exact hS x
  have : CompleteSpace S.range := hanti.isClosed_range S.uniformContinuous |>.completeSpace_coe
  have hsurj : S.range = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [orthogonal_range, hker _ hS']
  let e := ContinuousLinearEquiv.ofBijective S (hker _ hS) hsurj
  let R := e.symm.toContinuousLinearMap
  have hRight (x : H) : S (R x) = x :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply S _ _ x
  have hLeft (x : H) : R (S x) = x :=
    ContinuousLinearEquiv.ofBijective_symm_apply_apply S _ _ x
  refine ⟨R, ext hRight, ext hLeft, opNorm_le_bound _ (inv_nonneg.mpr hr.le) ?_⟩
  intro x
  rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
  have h : r * ‖R x‖ ≤ ‖S (R x)‖ := hS (R x)
  rwa [hRight] at h

/-- The difference between a left inverse and a right inverse is bounded by the sum of
the shift and operator differences, times the two inverse norms. -/
theorem resolvent_perturbation_le (A B R T : H →L[ℂ] H) (z w : ℂ)
    (hR : R * shiftedOperator A z = 1) (hT : shiftedOperator B w * T = 1) :
    ‖R - T‖ ≤ ‖R‖ * (‖w - z‖ + ‖A - B‖) * ‖T‖ := by
  have hdiff : shiftedOperator B w - shiftedOperator A z =
      (w - z) • (1 : H →L[ℂ] H) + (A - B) := by
    simp only [shiftedOperator, one_def, sub_smul]
    abel
  have heq : R - T = R * (shiftedOperator B w - shiftedOperator A z) * T := by
    rw [mul_sub, sub_mul, mul_assoc R (shiftedOperator B w), hR, hT, mul_one, one_mul]
  have hshift : ‖(w - z) • (1 : H →L[ℂ] H)‖ ≤ ‖w - z‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le
  let D := shiftedOperator B w - shiftedOperator A z
  have hD : ‖D‖ ≤ ‖w - z‖ + ‖A - B‖ := by
    rw [show D = _ from hdiff]
    exact (norm_add_le _ _).trans (add_le_add hshift le_rfl)
  calc
    ‖R - T‖ = ‖R * D * T‖ := congrArg norm heq
    _ ≤ (‖R‖ * ‖D‖) * ‖T‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖R‖ * (‖w - z‖ + ‖A - B‖) * ‖T‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (norm_nonneg _)) (norm_nonneg _)

/-- Two operators with positive numerical-range margins have resolvents whose distance
is controlled by the operator and shift perturbations divided by the product of the margins. -/
theorem hilbert_resolvent_pair_of_separation [CompleteSpace H]
    (A B : H →L[ℂ] H) (z w : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hA : ∀ a ∈ numericalRange A, r ≤ ‖z - a‖)
    (hB : ∀ b ∈ numericalRange B, s ≤ ‖w - b‖) :
    ∃ R T : H →L[ℂ] H,
      shiftedOperator A z * R = 1 ∧ R * shiftedOperator A z = 1 ∧ ‖R‖ ≤ r⁻¹ ∧
      shiftedOperator B w * T = 1 ∧ T * shiftedOperator B w = 1 ∧ ‖T‖ ≤ s⁻¹ ∧
      ‖R - T‖ ≤ r⁻¹ * (‖w - z‖ + ‖A - B‖) * s⁻¹ := by
  obtain ⟨R, hR, hR', hRn⟩ := hilbert_resolvent_of_separation A z hr hA
  obtain ⟨T, hT, hT', hTn⟩ := hilbert_resolvent_of_separation B w hs hB
  refine ⟨R, T, hR, hR', hRn, hT, hT', hTn, ?_⟩
  exact (resolvent_perturbation_le A B R T z w hR' hT).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hRn (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      hTn (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hr.le)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))))

end Qatlib.Foundations.OpCalculus.ContourCalc
