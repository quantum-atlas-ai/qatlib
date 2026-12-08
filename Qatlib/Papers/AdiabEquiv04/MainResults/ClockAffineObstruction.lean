/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# An endpoint obstruction for a reciprocal-accuracy time threshold

The scalar estimates below isolate the lower-bound argument for the
affine threshold in [AharonovEtAl2007Adiabatic], Theorem 2.1, Eq. (2).
The expansion of the exact evolution coefficients is a hypothesis of
the first estimate.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Unequal endpoint magnitudes prevent leading-order phase cancellation. -/
theorem affine_endpoint_norm_floor (left right : ℂ) (b phase : ℝ → ℂ) (K : ℝ)
    (hphase : ∀ T, ‖phase T‖ = 1)
    (hexp : ∀ T : ℝ, 0 < T →
      ‖b T - (right * phase T - left) / ((T : ℂ) * Complex.I)‖ ≤ K / T ^ 2)
    (hd : ‖right‖ < ‖left‖) :
    ∀ T : ℝ, 2 * K / (‖left‖ - ‖right‖) ≤ T → 0 < T →
      ((‖left‖ - ‖right‖) / 2) / T ≤ ‖b T‖ := by
  intro T hlarge hT
  let d := ‖left‖ - ‖right‖
  have hd' : 0 < d := sub_pos.mpr hd
  let lead := (right * phase T - left) / ((T : ℂ) * Complex.I)
  have hEdge : d ≤ ‖right * phase T - left‖ := by
    calc
      d = ‖left‖ - ‖right * phase T‖ := by simp [d, hphase]
      _ ≤ ‖left - right * phase T‖ := norm_sub_norm_le _ _
      _ = _ := norm_sub_rev _ _
  have hD : ‖(T : ℂ) * Complex.I‖ = T := by
    simp [Complex.norm_real, Real.norm_of_nonneg hT.le]
  have hLead : d / T ≤ ‖lead‖ := by
    dsimp only [lead]
    rw [norm_div, hD]
    exact div_le_div_of_nonneg_right hEdge hT.le
  have hPerturb : ‖lead‖ - ‖b T‖ ≤ K / T ^ 2 := by
    calc
      _ ≤ ‖lead - b T‖ := norm_sub_norm_le _ _
      _ = ‖b T - lead‖ := norm_sub_rev _ _
      _ ≤ _ := hexp T hT
  have hK : K ≤ d / 2 * T := by
    have h := (div_le_iff₀ hd').mp (show 2 * K / d ≤ T from hlarge)
    linarith only [h, mul_comm d T]
  have hRemainder : K / T ^ 2 ≤ (d / 2) / T := by
    rw [pow_two, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hT).2 hK) hT.le
  have hhalf : d / T = (d / 2) / T + (d / 2) / T := by ring
  change (d / 2) / T ≤ ‖b T‖
  linarith only [hLead, hPerturb, hRemainder, hhalf]

/-- A uniform inverse-time error floor excludes every sufficient threshold with exponent below one. -/
theorem inverse_time_excludes_threshold (error : ℝ → ℝ) (a T₀ δ : ℝ)
    (ha : 0 < a) (hδ : δ < 1)
    (hlower : ∀ T : ℝ, T₀ ≤ T → 0 < T → a / T ≤ error T)
    (C ε₀ : ℝ) (hC : 0 < C) (hε₀ : 0 < ε₀) :
    ∃ T ε : ℝ, T₀ ≤ T ∧ 0 < T ∧ 0 < ε ∧ ε ≤ ε₀ ∧ C / ε ^ δ ≤ T ∧ ε < error T := by
  let B := C * (2 / a) ^ δ
  have hB : 0 < B := mul_pos hC (Real.rpow_pos_of_pos (by positivity) _)
  let T := max (max (max 1 T₀) (a / (2 * ε₀))) (B ^ (1 / (1 - δ)))
  have hT₀ : T₀ ≤ T := (le_max_right 1 T₀).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hT : 0 < T := zero_lt_one.trans_le
    ((le_max_left 1 T₀).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hSmall : a / (2 * ε₀) ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  let ε := (a / 2) / T
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεcap : ε ≤ ε₀ := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * ε₀)).mp hSmall
    apply (div_le_iff₀ hT).2
    linarith only [h, mul_comm T ε₀, show T * (2 * ε₀) = 2 * (T * ε₀) by ring]
  have hPow : B ≤ T ^ (1 - δ) := by
    have he : (1 / (1 - δ)) * (1 - δ) = 1 :=
      div_mul_cancel₀ 1 (sub_pos.mpr hδ).ne'
    calc
      B = (B ^ (1 / (1 - δ))) ^ (1 - δ) := by
        rw [← Real.rpow_mul hB.le, he, Real.rpow_one]
      _ ≤ T ^ (1 - δ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hB.le _) (le_max_right _ _) (sub_nonneg.mpr hδ.le)
  have hInv : ε⁻¹ = (2 / a) * T := by
    dsimp only [ε]
    field_simp [ha.ne', hT.ne']
  refine ⟨T, ε, hT₀, hT, hε, hεcap, ?_, ?_⟩
  · calc
      C / ε ^ δ = B * T ^ δ := by
        rw [div_eq_mul_inv, ← Real.inv_rpow hε.le, hInv, Real.mul_rpow (by positivity) hT.le]
        unfold B
        ring
      _ ≤ T ^ (1 - δ) * T ^ δ := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hT.le _)
      _ = T := by rw [← Real.rpow_add hT, sub_add_cancel, Real.rpow_one]
  · exact (div_lt_div_of_pos_right (by linarith : a / 2 < a) hT).trans_le (hlower T hT₀ hT)

/-- The endpoint coefficients of the affine two-level example exceed any
proposed exponent-below-one threshold given their second-order expansion. -/
theorem two_level_affine_threshold (b phase : ℝ → ℂ) (K δ C ε₀ : ℝ)
    (hphase : ∀ T, ‖phase T‖ = 1) (hδ : δ < 1) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (hexp :
      let left : ℂ := ((-(1 / 4) : ℝ) : ℂ)
      let right : ℂ := ((-(1 / (8 * Real.sqrt 2)) : ℝ) : ℂ)
      ∀ T : ℝ, 0 < T →
        ‖b T - (right * phase T - left) / ((T : ℂ) * Complex.I)‖ ≤ K / T ^ 2) :
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ε ≤ ε₀ ∧ C / ε ^ δ ≤ T ∧ ε < ‖b T‖ := by
  let left : ℂ := ((-(1 / 4) : ℝ) : ℂ)
  let right : ℂ := ((-(1 / (8 * Real.sqrt 2)) : ℝ) : ℂ)
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hr : 0 < 8 * Real.sqrt 2 := by positivity
  have hd : ‖right‖ < ‖left‖ := by
    have hf : 0 ≤ (1 : ℝ) / (8 * Real.sqrt 2) := by positivity
    simp only [right, left, Complex.norm_real, norm_neg, Real.norm_of_nonneg hf,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    exact (div_lt_div_iff₀ hr (by norm_num)).2 (by linarith)
  have h := affine_endpoint_norm_floor left right b phase K hphase hexp hd
  obtain ⟨T, ε, _, hT, hε, hεcap, hTime, hErr⟩ :=
    inverse_time_excludes_threshold (fun T => ‖b T‖) ((‖left‖ - ‖right‖) / 2)
      (2 * K / (‖left‖ - ‖right‖)) δ (by linarith) hδ h C ε₀ hC hε₀
  exact ⟨T, ε, hT, hε, hεcap, hTime, hErr⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
