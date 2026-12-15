/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.Influence26.InfluenceBound.Main
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.CubeMvPolynomial
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.Theorem43DistAAEquivalenceDist

/-!
# Influence under product and slice distributions

The exponent-seven influence theorem on the uniform Boolean cube supplies the premise
of the distributional transfer theorems in `Qatlib.Concepts.ProbabilityCore.DistributionAA`.
Slice influence here is the squared change under a coordinate flip, averaged over the
slice. The function is defined on the whole cube, including the flipped points.

The polynomial witnesses for arbitrary fixed biases are existential. At bias one half
the explicit threshold `sliceTransferS` is retained for the middle slice.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

open Qatlib.Concepts.ProbabilityCore.DistributionAA
open scoped BigOperators

/-- The fair product expectation is the unweighted mean of the cube values. -/
private theorem fair_product_expect_eq_mean (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    cubeExpect n (muFamily (1 / 2) n) f = (∑ x, f x) / 2 ^ n := by
  classical
  have weight (x : Fin n → Bool) : muFamily (1 / 2) n x = ((2 : ℝ) ^ n)⁻¹ := by
    calc
      _ = ∏ _i : Fin n, (1 / 2 : ℝ) := by
        unfold muFamily muWeight
        apply Finset.prod_congr rfl
        intro i _
        cases hx : x i <;> norm_num
      _ = _ := by simp [one_div]
  calc
    _ = ∑ x : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * f x := by
      simp only [cubeExpect, weight]
    _ = _ := by rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- A bit flip is a point update at exactly the selected coordinate. -/
private theorem coordinate_flip_eq_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    cubeFlip x i = Function.update x i (!x i) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [cubeFlip]
  · simp [cubeFlip, h]

/-- The exponent-seven bound for `CubeDegreeLE` functions under the fair product law.
Both variance and flip influence use `DistributionAA`'s weighted definitions. -/
theorem fair_product_seventh_power_influence :
    AAWith (muFamily (1 / 2)) (fun v d => (v / (d : ℝ)) ^ 7) := by
  classical
  intro n d v hv _hvq f hb hd hvar
  obtain ⟨p, hdeg, heval⟩ := cube_degree_to_mv_polynomial hd
  let F : (Fin n → Bool) → ℝ :=
    fun x => MvPolynomial.eval (fun j => if x j then (1 : ℝ) else 0) p
  have hF : F = f := funext heval
  have hbF : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := by
    rw [hF]
    exact hb
  have hvF : v ≤ (∑ x, (F x - (∑ y, F y) / 2 ^ n) ^ 2) / 2 ^ n := by
    simpa only [hF, cubeVar, fair_product_expect_eq_mean] using hvar
  obtain ⟨i, hi⟩ := aaronson_ambainis n d p hdeg hbF v hv hvF
  change (v / (d : ℝ)) ^ 7 ≤
    (∑ x, (F x - F (Function.update x i (!x i))) ^ 2) / 2 ^ n at hi
  refine ⟨i, ?_⟩
  simpa only [hF, cubeInf, fair_product_expect_eq_mean, coordinate_flip_eq_update] using hi

/-- The fair product distribution satisfies the existential polynomial influence property
with constant one and exponent seven. -/
theorem fair_product_polynomial_influence : AAHolds (muFamily (1 / 2)) := by
  refine ⟨1, 7, zero_lt_one, ?_⟩
  simpa only [one_mul] using fair_product_seventh_power_influence

/-- Each fixed interior bias has a polynomial squared-flip influence bound on both its
Bernoulli product law and its uniform Hamming slice of weight `⌊p n⌋`. -/
theorem biased_product_and_slice_polynomial_influence
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    AAHolds (muFamily p) ∧ AAHolds (nuFamily p) := by
  exact ⟨(corollary48BiasedProductAAEquivalence (1 / 2) p
      (by norm_num) (by norm_num) hp0 hp1).1 fair_product_polynomial_influence,
    (theorem43DistributionalAAEquivalence (1 / 2) p
      (by norm_num) (by norm_num) hp0 hp1).1 fair_product_polynomial_influence⟩

/-- At bias one half, the explicit product-to-slice transfer applies directly to the
seventh-power witness. -/
theorem middle_slice_transfer_influence :
    AAWith (nuFamily (1 / 2)) (sliceTransferS (fun v d => (v / (d : ℝ)) ^ 7)) := by
  have hrange : ∀ v : ℝ, 0 < v → v ≤ 1 / 4 → ∀ d : ℕ,
      (v / (d : ℝ)) ^ 7 ∈ Set.Icc 0 1 := by
    intro v hv hvq d
    obtain ⟨h0, h1⟩ := cube_aa_ratio_range hv hvq d
    exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩
  exact (proposition412ProductSliceTransfer (1 / 2) (by norm_num) (by norm_num)
    (fun v d => (v / (d : ℝ)) ^ 7) hrange).1 fair_product_seventh_power_influence

end Qatlib.Papers.Influence26.InfluenceBound
