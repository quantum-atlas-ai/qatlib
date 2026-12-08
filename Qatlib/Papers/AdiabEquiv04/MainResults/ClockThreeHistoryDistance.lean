/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockOverlapDistance
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeHistory

@[expose] public section

/-!
# Accuracy of the three-local circuit-history ground state

For [AharonovEtAl2007Adiabatic], Lemma 3.19, printed pp. 19–20,
the penalty J = ε⁻²L⁶ gives a squared Euclidean error at most
64ε²/(cL) when the legal final gap is at least c/L³.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- At the printed penalty, the actual final three-local ground state is
within squared Euclidean distance `64ε²/(cL)` of the circuit history, up to phase. -/
theorem source_three_history_error_sq {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) (hwidth : n ≤ 2 * L)
    (hSize : 16 * ε ^ 2 ≤ (L : ℝ))
    (hlegal : GapAtLeast (restrict (legalClockEmbed n L) (sourcePath n L hL gates 1)
      (legal_clock_embed_isometry n L)) (c / (L : ℝ) ^ 3)) :
    ∃ (χ : Vector (TotalBasis n L)) (z : ℂ),
      IsGroundVector (sourcePathThree n L hL gates ((ε ^ 2)⁻¹ * (L : ℝ) ^ 6) 1) χ ∧
      Complex.normSq z = 1 ∧
      l2Dist (historyState gates) (z • χ) ^ 2 ≤ 64 * ε ^ 2 / (c * (L : ℝ)) := by
  let ℓ : ℝ := L
  let K := (n : ℝ) + 2 * ℓ
  let γ := c / ℓ ^ 3
  let J := (ε ^ 2)⁻¹ * ℓ ^ 6
  have hℓ : 1 ≤ ℓ := by
    change 1 ≤ (L : ℝ)
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) hL)
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hK₀ : 0 < K := by dsimp only [K]; positivity
  have hK : K ≤ 4 * ℓ := by
    have hw : (n : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hwidth
    change (n : ℝ) ≤ 2 * ℓ at hw
    dsimp only [K]
    linarith
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hε₂ : 0 < ε ^ 2 := by positivity
  have hl5 : ℓ ≤ ℓ ^ 5 := by
    calc
      _ = ℓ * 1 := (mul_one _).symm
      _ ≤ ℓ * ℓ ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hℓ) hℓ₀.le
      _ = _ := by ring
  have hJ16 : 16 * ℓ ≤ J := by
    dsimp only [J]
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hε₂).2
    calc
      _ = (16 * ε ^ 2) * ℓ := by ring
      _ ≤ ℓ ^ 5 * ℓ := mul_le_mul_of_nonneg_right (hSize.trans hl5) hℓ₀.le
      _ = _ := by ring
  have hJ : 2 * K < J := by linarith
  have hJ₂ : J / 2 ≤ J - 2 * K := by linarith
  have hJ₀ : 0 < J / 2 := by linarith
  have hError : K ^ 2 / (γ * (J - 2 * K)) ≤ 32 * ε ^ 2 / (c * ℓ) := by
    calc
      _ ≤ (4 * ℓ) ^ 2 / (γ * (J - 2 * K)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hK₀.le hK 2)
          (mul_nonneg hγ.le (sub_pos.mpr hJ).le)
      _ ≤ (4 * ℓ) ^ 2 / (γ * (J / 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hγ hJ₀)
          (mul_le_mul_of_nonneg_left hJ₂ hγ.le)
      _ = _ := by
        dsimp only [γ, J]
        field_simp [hc.ne', hℓ₀.ne', hε.ne']
        ring
  obtain ⟨χ, hχ, ho⟩ := source_three_history_overlap hL gates J γ hJ hγ hlegal
  obtain ⟨z, hz, hd⟩ :=
    overlap_phase_distance_sq (historyState gates) χ (history_state_normalized gates) hχ.1
  refine ⟨χ, z, hχ, hz, ?_⟩
  change l2Dist (historyState gates) (z • χ) ^ 2 ≤ 64 * ε ^ 2 / (c * ℓ)
  calc
    _ ≤ 2 * (1 - Complex.normSq (innerVec (historyState gates) χ)) := hd
    _ ≤ 2 * (32 * ε ^ 2 / (c * ℓ)) := by linarith
    _ = _ := by ring

/-- Lemma 3.19, with an explicit length threshold, gives the printed
`ε` guarantee for the actual three-local final ground state. -/
theorem source_three_history_error {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) (hwidth : n ≤ 2 * L)
    (hSize : 16 * ε ^ 2 ≤ (L : ℝ)) (hLarge : 64 ≤ c * (L : ℝ))
    (hlegal : GapAtLeast (restrict (legalClockEmbed n L) (sourcePath n L hL gates 1)
      (legal_clock_embed_isometry n L)) (c / (L : ℝ) ^ 3)) :
    ∃ (χ : Vector (TotalBasis n L)) (z : ℂ),
      IsGroundVector (sourcePathThree n L hL gates ((ε ^ 2)⁻¹ * (L : ℝ) ^ 6) 1) χ ∧
      Complex.normSq z = 1 ∧ l2Dist (historyState gates) (z • χ) ≤ ε := by
  have hpos : 0 < c * (L : ℝ) := lt_of_lt_of_le (by norm_num) hLarge
  have hs : 64 * ε ^ 2 / (c * (L : ℝ)) ≤ ε ^ 2 := by
    apply (div_le_iff₀ hpos).2
    calc
      _ ≤ (c * (L : ℝ)) * ε ^ 2 := mul_le_mul_of_nonneg_right hLarge (sq_nonneg ε)
      _ = _ := mul_comm _ _
  obtain ⟨χ, z, hχ, hz, hd⟩ := source_three_history_error_sq hL gates ε c hε hc hwidth hSize hlegal
  exact ⟨χ, z, hχ, hz, le_of_sq_le_sq (hd.trans hs) hε.le⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
