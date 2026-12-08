/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-error reconstruction from two rank estimates

[McArdleGilyenBerta2022], Corollary 3.1 reconstructs the Betti number from the
square roots of the simplex density and the conditional Betti rank ratio.
We use a known upper bound on the Betti number to select conservative
tolerances, retaining all higher-order terms in the product. The bound
applies on the event that both amplitude estimates meet their tolerances.
-/

set_option autoImplicit false

namespace Qatlib.Papers.StreamlineTDA22

/-- Truncate a real amplitude estimate to the interval `[0,1]`. -/
noncomputable def clipAmplitude (z : ℝ) : ℝ := max 0 (min 1 z)

/-- A relative-error interval about a target in `[0,1]) still contains the clipped estimate. -/
private theorem clipAmplitude_bounds {x z t : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ht : 0 ≤ t) (hz : |z - x| ≤ t * x) :
    (1 - t) * x ≤ clipAmplitude z ∧ clipAmplitude z ≤ (1 + t) * x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have htx := mul_nonneg ht hx₀
  unfold clipAmplitude
  constructor
  · apply le_max_of_le_right
    exact le_min (by linarith) (by linarith)
  · exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

/-- Let `D` count all candidate simplices, `s` the early simplices, and `β` the
persistent rank. For `0 < Δ ≤ β ≤ B`, the first tolerance uses the known
upper bound `B` and the first target amplitude. The second tolerance uses only
`Δ`, `s` and `B`. Squaring and multiplying the clipped estimates gives
absolute error at most `Δ` in the reconstructed rank. -/
theorem clipped_betti_error_le (D s β B Δ : ℝ) (hs : 0 < s) (hsD : s ≤ D)
    (hβs : β ≤ s) (hβB : β ≤ B) (hΔ : 0 < Δ) (hΔβ : Δ ≤ β) :
    ∀ x y : ℝ,
      |x - Real.sqrt (s / D)| ≤ (Δ / (8 * B)) * Real.sqrt (s / D) →
      |y - Real.sqrt (β / s)| ≤ Δ / (8 * Real.sqrt (s * B)) →
      |D * clipAmplitude x ^ 2 * clipAmplitude y ^ 2 - β| ≤ Δ := by
  intro x y hx hy
  have hD : 0 < D := hs.trans_le hsD
  have hβ : 0 < β := hΔ.trans_le hΔβ
  have hB : 0 < B := hβ.trans_le hβB
  let t := Δ / (8 * β)
  let X := Real.sqrt (s / D)
  let Y := Real.sqrt (β / s)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * β)).mpr
    linarith
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hX₁ : X ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hD).mpr hsD)
  have hY₁ : Y ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hs).mpr hβs)
  have hx' : |x - X| ≤ t * X :=
    hx.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hΔ.le (by positivity) (by gcongr)) hX)
  have hy_scale : Real.sqrt (s * β) * Y = β := by
    dsimp [Y]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ s * β)]
    have h : s * β * (β / s) = β ^ 2 := by field_simp
    rw [h, Real.sqrt_sq hβ.le]
  have hy' : |y - Y| ≤ t * Y := calc
    _ ≤ Δ / (8 * Real.sqrt (s * B)) := hy
    _ ≤ Δ / (8 * Real.sqrt (s * β)) :=
      div_le_div_of_nonneg_left hΔ.le (by positivity) (by gcongr)
    _ = t * Y := by
      have hroot : 0 < Real.sqrt (s * β) := by positivity
      have hY_eq : Y = β / Real.sqrt (s * β) :=
        (eq_div_iff hroot.ne').mpr ((mul_comm _ _).trans hy_scale)
      rw [hY_eq]
      dsimp [t]
      field_simp
  obtain ⟨hx₀, hx₁⟩ := clipAmplitude_bounds hX hX₁ ht hx'
  obtain ⟨hy₀, hy₁⟩ := clipAmplitude_bounds hY hY₁ ht hy'
  have hfactor : D * X ^ 2 * Y ^ 2 = β := by
    dsimp [X, Y]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have htβ : 8 * t * β = Δ := by dsimp [t]; field_simp
  have hminus : 0 ≤ 1 - t := by linarith
  have hplus : 0 ≤ 1 + t := by positivity
  have hclip (z : ℝ) : 0 ≤ clipAmplitude z := le_max_left _ _
  have hlo : (1 - t) ^ 4 * β ≤ D * clipAmplitude x ^ 2 * clipAmplitude y ^ 2 := calc
    _ = D * ((1 - t) * X) ^ 2 * ((1 - t) * Y) ^ 2 := by rw [← hfactor]; ring
    _ ≤ _ := by gcongr
  have hhi : D * clipAmplitude x ^ 2 * clipAmplitude y ^ 2 ≤ (1 + t) ^ 4 * β := calc
    _ ≤ D * ((1 + t) * X) ^ 2 * ((1 + t) * Y) ^ 2 := by gcongr <;> apply hclip
    _ = _ := by rw [← hfactor]; ring
  have hpow_lo : 1 - 8 * t ≤ (1 - t) ^ 4 := by
    have h : 1 - 2 * t ≤ (1 - t) ^ 2 := by nlinarith [sq_nonneg t]
    have hsq := pow_le_pow_left₀ (show 0 ≤ 1 - 2 * t by linarith) h 2
    nlinarith [sq_nonneg t]
  have hpow_hi : (1 + t) ^ 4 ≤ 1 + 8 * t := by
    have h : (1 + t) ^ 2 ≤ 1 + 3 * t := by
      nlinarith [mul_nonneg ht (show 0 ≤ 1 - t by linarith)]
    have hsq := pow_le_pow_left₀ (sq_nonneg (1 + t)) h 2
    have h' : (1 + 3 * t) ^ 2 ≤ 1 + 8 * t := by
      nlinarith [mul_nonneg ht (show 0 ≤ 2 - 9 * t by linarith)]
    simpa only [← pow_mul] using hsq.trans h'
  have hlo' := (mul_le_mul_of_nonneg_right hpow_lo hβ.le).trans hlo
  have hhi' := hhi.trans (mul_le_mul_of_nonneg_right hpow_hi hβ.le)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Qatlib.Papers.StreamlineTDA22
