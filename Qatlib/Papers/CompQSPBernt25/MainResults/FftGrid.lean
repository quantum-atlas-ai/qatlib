/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.Alg1CoefficientProgramCorrectedComp

@[expose] public section

/-!
# Uniform sampling bound for canonical complementary polynomials

The corrected FFT sampling threshold has the joint scaling stated in
arXiv:2406.04246v2, Theorem 3.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

namespace Qatlib.Papers.CompQSPBernt25.MainResults

set_option maxHeartbeats 650000 in
/-- The threshold with the aliasing correction in Theorem 3 admits a power-of-two
grid with runtime parameter uniform in the degree, margin and coefficient tolerance. -/
theorem corrected_grid_bound (d : ℕ) (δ ε : ℝ) (hd : 0 < d)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1) :
    let ρ := (1 / (1 - δ)) ^ (1 / (d : ℝ))
    let r := min (2 : ℝ) ρ
    ∃ m : ℕ, 1 ≤ m ∧ d + 1 ≤ 2 ^ m ∧
      Nat.ceil (2 / Real.log r * Real.log (max 2 (8 * Real.log (1 / δ) / (r - 1) / ε))) ≤
        2 ^ m ∧
      (2 ^ m : ℝ) ≤ 64 * ((d : ℝ) / δ) * (1 + Real.log ((d : ℝ) / (δ * ε))) := by
  let ρ : ℝ := (1 / (1 - δ)) ^ (1 / (d : ℝ))
  let r := min (2 : ℝ) ρ
  let D : ℝ := (d : ℝ) / δ
  let T : ℝ := (d : ℝ) / (δ * ε)
  let L : ℝ := 1 + Real.log T
  change ∃ m : ℕ, 1 ≤ m ∧ d + 1 ≤ 2 ^ m ∧
    Nat.ceil (2 / Real.log r * Real.log (max 2 (8 * Real.log (1 / δ) / (r - 1) / ε))) ≤
      2 ^ m ∧ (2 ^ m : ℝ) ≤ 64 * D * L
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hD1 : 1 ≤ D := (le_div_iff₀ hδ).2 (by linarith)
  have hdD : (d : ℝ) ≤ D := (le_div_iff₀ hδ).2 (by nlinarith)
  have hD0 : 0 < D := by linarith
  have hT : T = D / ε := by dsimp [T, D]; ring
  have hDT : D ≤ T := by rw [hT]; exact (le_div_iff₀ hε).2 (by nlinarith)
  have hT1 : 1 ≤ T := hD1.trans hDT
  have hT0 : 0 < T := by linarith
  have hδD : 1 / δ ≤ D := div_le_div_of_nonneg_right hd1 hδ.le
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hDL : D ≤ D * L := by nlinarith
  have hcδ : 0 < 1 - δ := by linarith
  have hb : 0 < 1 / (1 - δ) := by positivity
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hb _
  have hr : 0 < r := lt_min (by norm_num) hρ
  have hlogb : δ ≤ Real.log (1 / (1 - δ)) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hcδ]
  have hlogρ : 1 / D ≤ Real.log ρ := by
    have h := mul_le_mul_of_nonneg_left hlogb (show 0 ≤ 1 / (d : ℝ) by positivity)
    rw [show Real.log ρ = (1 / (d : ℝ)) * Real.log (1 / (1 - δ)) from Real.log_rpow hb _]
    have hrecip : 1 / D = (1 / (d : ℝ)) * δ := by
      dsimp only [D]
      rw [one_div, inv_div]
      ring
    rwa [hrecip]
  have h2l : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have h2u : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hsmall : 1 / (2 * D) ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * D)).2
    linarith
  have hlogr : 1 / (2 * D) ≤ Real.log r := by
    rcases le_total (2 : ℝ) ρ with h | h
    · simpa only [r, min_eq_left h] using hsmall.trans h2l
    · change _ ≤ Real.log (min (2 : ℝ) ρ)
      rw [min_eq_right h]
      refine le_trans ?_ hlogρ
      exact div_le_div_of_nonneg_left zero_le_one hD0 (by linarith)
  have hlogr0 : 0 < Real.log r := lt_of_lt_of_le (by positivity) hlogr
  have hrsub : 1 / (2 * D) ≤ r - 1 := hlogr.trans (Real.log_le_sub_one_of_pos hr)
  have hrsub0 : 0 < r - 1 := lt_of_lt_of_le (by positivity) hrsub
  have hInvSub : 1 / (r - 1) ≤ 2 * D := by
    apply (div_le_iff₀ hrsub0).2
    have hs := (div_le_iff₀ (show 0 < 2 * D by positivity)).1 hrsub
    linarith
  have hLead : 2 / Real.log r ≤ 4 * D := by
    apply (div_le_iff₀ hlogr0).2
    have hh := (div_le_iff₀ (show 0 < 2 * D by positivity)).1 hlogr
    linarith
  have hδlog : Real.log (1 / δ) ≤ D := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / δ by positivity)
    linarith
  have hδlog0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith))
  let B : ℝ := max 2 (8 * Real.log (1 / δ) / (r - 1) / ε)
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left ..)
  have hB2 : 2 ≤ B := le_max_left ..
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg (by linarith only [hB2])
  have hB : B ≤ 16 * T ^ 2 := by
    apply max_le
    · nlinarith only [hT1, sq_nonneg (T - 1)]
    calc
      8 * Real.log (1 / δ) / (r - 1) / ε =
          8 * Real.log (1 / δ) * (1 / (r - 1)) / ε := by ring
      _ ≤ (8 * D * (2 * D)) / ε := by
        apply (div_le_div_iff_of_pos_right hε).2
        exact mul_le_mul (by linarith) hInvSub (by positivity) (by positivity)
      _ = 16 * D * T := by rw [hT]; ring
      _ ≤ 16 * T ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hDT) hT0.le]
  have hlogB : Real.log B ≤ 4 + 2 * Real.log T := by
    have h := Real.log_le_log hB0 hB
    rw [Real.log_mul (by norm_num : (16:ℝ) ≠ 0) (pow_ne_zero _ hT0.ne'),
      Real.log_pow, show (16:ℝ) = 2^4 by norm_num, Real.log_pow] at h
    norm_num at h
    linarith
  let U := 2 / Real.log r * Real.log B
  have hU0 : 0 ≤ U :=
    mul_nonneg (by positivity) hlogB0
  have hU : U ≤ 16 * D * L := by
    calc
      U ≤ (4 * D) * (4 + 2 * Real.log T) :=
        mul_le_mul hLead hlogB hlogB0 (by positivity)
      _ ≤ 16 * D * L := by dsimp [L]; nlinarith only [mul_nonneg hD0.le hlogT]
  let N := d + 1 + Nat.ceil U
  have hNreal : (N : ℝ) ≤ 19 * D * L := by
    have hceil := (Nat.ceil_lt_add_one hU0).le
    dsimp [N]
    push_cast
    nlinarith only [hceil, hU, hdD, hD1, hDL]
  have hex : ∃ m : ℕ, N ≤ 2 ^ m := ⟨N, Nat.lt_two_pow_self.le⟩
  let m := Nat.find hex
  have hNm : N ≤ 2 ^ m := Nat.find_spec hex
  have hm : 1 ≤ m := by
    by_contra hh
    have hm0 : m = 0 := by omega
    simp only [hm0, pow_zero] at hNm
    dsimp [N] at hNm
    omega
  have hupper : 2 ^ m ≤ 2 * N := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hsmall : ¬ N ≤ 2 ^ k := Nat.find_min hex (by change k < m; omega)
    rw [hk, pow_succ]
    omega
  refine ⟨m, hm, by dsimp [N] at hNm; omega, by change Nat.ceil U ≤ _; dsimp [N] at hNm; omega, ?_⟩
  have hupperR : (2 ^ m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hupper
  nlinarith only [hupperR, hNreal, mul_nonneg hD0.le (show 0 ≤ L by linarith only [hL])]

/-- A grid of the joint source order suffices for the actual canonical
FFT coefficients of Algorithm 1, under the printed margin hypothesis. -/
theorem source_algorithm_one_coefficient_scale (P : Polynomial ℂ) (d : ℕ)
    (δ ε : ℝ) (hd : 0 < d) (hPdeg : P.natDegree ≤ d)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) :
    ∃ (Q : Polynomial ℂ) (m : ℕ), Q.natDegree ≤ d ∧ 0 < (Q.eval 0).re ∧
      (Q.eval 0).im = 0 ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
      1 ≤ m ∧ d + 1 ≤ 2 ^ m ∧
      (2 ^ m : ℝ) ≤ 64 * ((d : ℝ) / δ) * (1 + Real.log ((d : ℝ) / (δ * ε))) ∧
      ∀ n ≤ d, ‖Q.coeff n - (canonicalComplementFourierPolynomial P d m).coeff n‖ < ε := by
  obtain ⟨Q, hQdeg, hQre, hQim, hQnz, hUnit, _⟩ :=
    canonical_complement_schwarz_representation P d δ hPdeg hδ hδ1 hP
  obtain ⟨m, hm, hGrid, hThreshold, hScale⟩ :=
    corrected_grid_bound d δ ε hd hδ hδ1 hε hε1
  have hProgram := algorithm1CoefficientProgramCorrected P Q d m δ ε
    hd hPdeg hQdeg hδ hδ1 hε hε1 hP hQre hQim hQnz hUnit hm hGrid hThreshold
  refine ⟨Q, m, hQdeg, hQre, hQim, hQnz, hUnit, hm, hGrid, hScale, ?_⟩
  intro n hn
  have hnGrid : n < 2 ^ m := by omega
  rw [canonicalComplementFourierPolynomial_coeff P d m n hn]
  simpa only [Nat.mod_eq_of_lt hnGrid] using
    (hProgram.2.2.2.2 ⟨n, hnGrid⟩).2 hn

end Qatlib.Papers.CompQSPBernt25.MainResults
