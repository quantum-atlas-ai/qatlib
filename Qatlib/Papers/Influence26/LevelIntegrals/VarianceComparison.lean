/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Chain
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.PrintedAA

/-!
# Variance identities and the gain from coordinate averaging

[Turturean2026], §2.2 and Remark 8.5. The oscillation of a function bounds its
variance. Bounding the oscillation by the row budget then compares the two
different powers of variance obtained from the mean-increment inequality.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mean square distance from a constant is variance plus the squared bias. -/
theorem mean_square_eq_variance_add (f : Cube ι → ℝ) (c : ℝ) :
    mean (fun x => (f x - c)^2) = variance f + (mean f - c)^2 := by
  have hs : ∑ x, (f x - c)^2 =
      ∑ x, (f x - mean f)^2 + 2 * (mean f - c) * ∑ x, (f x - mean f) +
        ∑ _x : Cube ι, (mean f - c)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change (∑ x, (f x - c)^2) / _ = _ / _ + _
  rw [hs, Level.sum_sub_mean, mul_zero, add_zero, Level.sum_const_cube, add_div,
    mul_div_cancel_left₀ _ (by positivity)]

/-- A uniform bound on all row costs is at least twice the standard deviation. -/
theorem two_sqrt_variance_le_row_cost (f : Cube ι → ℝ) (a : Cube ι → ι → ℝ) (K : ℝ)
    (ha : ∀ x j, 0 ≤ a x j) (hs : ∀ x, ∑ j, a x j ≤ K)
    (hr : ∀ x y, |f x - f y| ≤ ∑ j ∈ diffSet x y, a x j) :
    2 * Real.sqrt (variance f) ≤ K := by
  classical
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let c := (f hi + f lo) / 2
  have diam := ((le_abs_self (f hi - f lo)).trans (Level.abs_sub_le_rowSum ha hr hi lo)).trans (hs hi)
  have K0 := (Finset.sum_nonneg (fun j _ => ha hi j)).trans (hs hi)
  have bound (x : Cube ι) : (f x - c)^2 ≤ (K/2)^2 := by
    have hx : |f x - c| ≤ K/2 := by
      apply abs_le.mpr; dsimp [c]
      constructor <;> linarith [hlo x (Finset.mem_univ x), hhi x (Finset.mem_univ x)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hm := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x))
    (show 0 ≤ (2:ℝ)^Fintype.card ι by positivity)
  rw [Level.sum_const_cube, mul_div_cancel_left₀ _ (by positivity)] at hm
  have hv := (Level.variance_le_sq_dist f c).trans hm
  have root := Real.sq_sqrt (Level.variance_nonneg f)
  nlinarith [Real.sqrt_nonneg (variance f)]

/-- When the variance is positive, the row-only averaging bound strictly exceeds
the direct cubic-variance estimate. -/
theorem averaging_strictly_improves_cubic {v K : ℝ} (hv : 0 < v)
    (hK : 2 * Real.sqrt v ≤ K) :
    v^3 / (144 * K^4) < Real.sqrt 15 / 125 * v^((5:ℝ)/2) / K^3 := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hK0 : 0 < K := by linarith
  have hc : 125 < (288:ℝ) * Real.sqrt 15 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)
    nlinarith [Real.sqrt_nonneg 15]
  have cmp : 125 * v^3 < 144 * Real.sqrt 15 * v^2 * Real.sqrt v * K := by
    calc
      _ < (288 * Real.sqrt 15) * v^3 := mul_lt_mul_of_pos_right hc (pow_pos hv 3)
      _ = (144 * Real.sqrt 15 * v^2) * (2 * (Real.sqrt v)^2) := by rw [Real.sq_sqrt hv.le]; ring
      _ = (144 * Real.sqrt 15 * v^2 * Real.sqrt v) * (2 * Real.sqrt v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
  rw [Bridge.rpow_five_halves hv.le]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_lt_mul_of_pos_right cmp (show 0 < K^3/125 by positivity) using 1 <;> ring

end Qatlib.Papers.Influence26.InfluenceBound
