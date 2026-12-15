/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CompQSPBernt25.MainResults.FftGrid
public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.Corollary31MetricBoundsComp

@[expose] public section

/-!
# Sampling Algorithm 1 for the autocorrelation loss

[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2),
Corollary 3.1 and §4.3. Feeding the tolerance in (4.13) through the coefficient
threshold gives a joint logarithm in the degree and the target loss. At fixed
degree and margin the dependence on the target loss is logarithmic.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- A power-of-two grid suffices for Algorithm 1 to attain the prescribed
autocorrelation loss in (4.2), with a bound uniform in degree, margin, and
tolerance. The per-coefficient tolerance is chosen from (4.13). -/
theorem source_algorithm_one_unitarity_scale (P : Polynomial ℂ) (d : ℕ)
    (δ η : ℝ) (hd : 0 < d) (hPdeg : P.natDegree ≤ d)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hη1 : η < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) :
    ∃ m : ℕ, 1 ≤ m ∧ d + 1 ≤ 2 ^ m ∧
      sourcePhiTilde P (canonicalComplementFourierPolynomial P d m) d < η ∧
      (2 ^ m : ℝ) ≤ 384 * ((d : ℝ) / δ) * (1 + Real.log ((d : ℝ) / (δ * η))) := by
  let C : ℝ := 3 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1)
  let ε : ℝ := η / C
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hC0 : 0 < C := by dsimp only [C]; positivity
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    nlinarith only [hd1, sq_nonneg (d : ℝ)]
  have hε : 0 < ε := div_pos hη hC0
  have hε1 : ε < 1 := (div_lt_iff₀ hC0).2 (by linarith only [hη1, hC1])
  obtain ⟨Q, m, hQdeg, _, _, _, hQunit, hm, hgrid, hbound, hcoeff⟩ :=
    source_algorithm_one_coefficient_scale P d δ ε hd hPdeg hδ hδ1 hε hε1 hP
  refine ⟨m, hm, hgrid, ?_, ?_⟩
  · have h := (corollary_3_1_metric_bounds P Q _ d ε hPdeg hQdeg
      (canonicalComplementFourierPolynomial_natDegree P d m) hε hε1 hQunit hcoeff).2
    change _ < C * ε at h
    rwa [show C * ε = η by dsimp only [ε]; field_simp] at h
  let T : ℝ := (d : ℝ) / (δ * η)
  have hT0 : 0 < T := by dsimp only [T]; positivity
  have hdT : (d : ℝ) ≤ T := by
    apply (le_div_iff₀ (mul_pos hδ hη)).2
    have hprod : δ * η ≤ 1 := by nlinarith only [hδ1, hη1, mul_nonneg hδ.le (sub_nonneg.mpr hη1.le)]
    nlinarith only [mul_nonneg hd0.le (sub_nonneg.mpr hprod)]
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (hd1.trans hdT)
  have hlogd : Real.log (d : ℝ) ≤ Real.log T := Real.log_le_log hd0 hdT
  have hCupper : C ≤ 18 * (d : ℝ)^2 := by
    dsimp only [C]
    nlinarith only [hd1, mul_nonneg hd0.le (sub_nonneg.mpr hd1)]
  have hlogC : Real.log C ≤ 5 + 2 * Real.log (d : ℝ) := by
    have h := Real.log_le_log hC0 hCupper
    rw [Real.log_mul (by norm_num : (18 : ℝ) ≠ 0) (pow_ne_zero _ hd0.ne'),
      Real.log_pow] at h
    have h₁₈ := Real.log_le_log (by norm_num : (0 : ℝ) < 18)
      (by norm_num : (18 : ℝ) ≤ 2^5)
    rw [Real.log_pow] at h₁₈
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h h₁₈ h₂
    linarith only [h, h₁₈, h₂]
  have hsub : (d : ℝ) / (δ * ε) = T * C := by
    dsimp only [T, ε]
    field_simp
  have hlog : 1 + Real.log ((d : ℝ) / (δ * ε)) ≤ 6 * (1 + Real.log T) := by
    rw [hsub, Real.log_mul hT0.ne' hC0.ne']
    linarith only [hlogC, hlogd, hlogT]
  refine hbound.trans ?_
  calc
    64 * ((d : ℝ) / δ) * (1 + Real.log ((d : ℝ) / (δ * ε))) ≤
        64 * ((d : ℝ) / δ) * (6 * (1 + Real.log T)) := by
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 384 * ((d : ℝ) / δ) * (1 + Real.log T) := by ring

/-- At fixed degree and margin, the same FFT output reaches the target loss
with a grid logarithmic in the inverse tolerance. The factor preceding this
logarithm records the dependence on the fixed degree and margin. -/
theorem source_algorithm_one_unitarity_fixed_degree_scale
    (P : Polynomial ℂ) (d : ℕ) (δ η : ℝ) (hd : 0 < d) (hPdeg : P.natDegree ≤ d)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hη1 : η < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) :
    ∃ m : ℕ, 1 ≤ m ∧ d + 1 ≤ 2 ^ m ∧
      sourcePhiTilde P (canonicalComplementFourierPolynomial P d m) d < η ∧
      (2 ^ m : ℝ) ≤ 384 * ((d : ℝ) / δ) * (1 + Real.log ((d : ℝ) / δ)) *
        (1 + Real.log (1 / η)) := by
  obtain ⟨m, hm, hgrid, herror, hbound⟩ :=
    source_algorithm_one_unitarity_scale P d δ η hd hPdeg hδ hδ1 hη hη1 hP
  refine ⟨m, hm, hgrid, herror, hbound.trans ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ Real.log ((d : ℝ) / δ) := Real.log_nonneg
    ((le_div_iff₀ hδ).mpr (by linarith only [hd1, hδ1]))
  have hB : 0 ≤ Real.log (1 / η) := Real.log_nonneg
    ((le_div_iff₀ hη).mpr (by linarith only [hη1]))
  rw [show (d : ℝ) / (δ * η) = ((d : ℝ) / δ) * (1 / η) by ring,
    Real.log_mul (by positivity) (by positivity), mul_assoc (384 * ((d : ℝ) / δ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [mul_nonneg hA hB]

end Qatlib.Papers.CompQSPBernt25.MainResults
