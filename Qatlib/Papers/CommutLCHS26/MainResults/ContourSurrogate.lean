/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The minimizer of the shifted contour surrogate

For the positive-integer kernel exponent `a = n + 1`, this verifies the
logarithmic derivatives, strict convexity, stationary equation, and unique
global minimizer in [AftabAnTrivisa2026], Lemma 3.3.

[Versioned source](https://arxiv.org/html/2606.11475v1)
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.CommutLCHS26.MainResults

open Set
open scoped Topology

/-- The real surrogate in Equation (3.6), with `n = a - 1`. -/
def contourSurrogate (n : ℕ) (b c d y : ℝ) : ℝ :=
  (b + 1) ^ n / ((y - 1) * (b + y) ^ n) *
    Real.exp (d * (1 - y) + (y ^ 2 - 1) / (4 * c ^ 2))

/-- The slope of the logarithm of the contour surrogate. -/
def contourSlope (n : ℕ) (b c d y : ℝ) : ℝ :=
  -d + y / (2 * c ^ 2) - 1 / (y - 1) - (n : ℝ) / (b + y)

/-- The contour surrogate is positive on its admissible half-line. -/
theorem contour_surrogate_pos (n : ℕ) {b c d y : ℝ} (hb : 0 ≤ b) (hy : 1 < y) :
    0 < contourSurrogate n b c d y := by
  have h₀ : 0 < b + 1 := by linarith
  have h₁ : 0 < y - 1 := sub_pos.mpr hy
  have h₂ : 0 < b + y := by linarith
  unfold contourSurrogate
  positivity

/-- Lemma 3.3's first derivative, for the logarithm of the actual surrogate. -/
theorem hasDerivAt_log_contour_surrogate (n : ℕ) {b c d y : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hy : 1 < y) :
    HasDerivAt (fun x => Real.log (contourSurrogate n b c d x))
      (contourSlope n b c d y) y := by
  have h₁ : 0 < y - 1 := sub_pos.mpr hy
  have h₂ : 0 < b + y := by linarith
  have hleft := ((hasDerivAt_id y).sub_const 1).log h₁.ne'
  have hright := ((hasDerivAt_id y).const_add b).log h₂.ne'
  have hexp :=
    (((hasDerivAt_id y).const_sub 1).const_mul d).add
      ((((hasDerivAt_id y).pow 2).sub_const 1).div_const (4 * c ^ 2))
  have h := (((hasDerivAt_const y (n * Real.log (b + 1))).sub hleft).sub
    (hright.const_mul (n : ℝ))).add hexp
  convert h.congr_of_eventuallyEq (f₁ := fun x => Real.log (contourSurrogate n b c d x))
    (by
      filter_upwards [Ioi_mem_nhds hy] with x hx
      have hbase : 0 < b + 1 := by linarith
      have hx₁ : 0 < x - 1 := sub_pos.mpr hx
      have hx₂ : 0 < b + x := by linarith [show 1 < x from hx]
      rw [contourSurrogate, Real.log_mul (div_ne_zero (pow_ne_zero _ hbase.ne')
        (mul_ne_zero hx₁.ne' (pow_ne_zero _ hx₂.ne'))) (Real.exp_ne_zero _),
        Real.log_div (pow_ne_zero _ hbase.ne') (mul_ne_zero hx₁.ne' (pow_ne_zero _ hx₂.ne')),
        Real.log_mul hx₁.ne' (pow_ne_zero _ hx₂.ne'), Real.log_pow, Real.log_pow, Real.log_exp]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
      ring) using 1
  unfold contourSlope
  simp only [id_eq]
  field_simp [hc.ne', h₁.ne', h₂.ne']
  ring

/-- The second derivative formula, written as the derivative of the contour slope. -/
theorem hasDerivAt_contour_slope (n : ℕ) {b c d y : ℝ} (hb : 0 ≤ b) (hy : 1 < y) :
    HasDerivAt (contourSlope n b c d)
      (1 / (2 * c ^ 2) + 1 / (y - 1) ^ 2 + (n : ℝ) / (b + y) ^ 2) y := by
  have h₁ : 0 < y - 1 := sub_pos.mpr hy
  have h₂ : 0 < b + y := by linarith
  have hl := (hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id y).sub_const 1) h₁.ne'
  have hr := (hasDerivAt_const y (n : ℝ)).div ((hasDerivAt_id y).const_add b) h₂.ne'
  have h := (((hasDerivAt_const y (-d)).add
    ((hasDerivAt_id y).div_const (2 * c ^ 2))).sub hl).sub hr
  change HasDerivAt (fun x => -d + x / (2 * c ^ 2) - 1 / (x - 1) - (n : ℝ) / (b + x))
    (1 / (2 * c ^ 2) + 1 / (y - 1) ^ 2 + (n : ℝ) / (b + y) ^ 2) y
  have h' := h.congr_of_eventuallyEq
    (f₁ := fun x => -d + x / (2 * c ^ 2) - 1 / (x - 1) - (n : ℝ) / (b + x))
    (Filter.Eventually.of_forall fun _ => rfl)
  simpa [neg_div, sub_neg_eq_add] using h'

/-- The second derivative of the logarithm agrees with Lemma 3.3 on the admissible half-line. -/
theorem deriv2_log_contour_surrogate (n : ℕ) {b c d y : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hy : 1 < y) :
    deriv (deriv (fun x => Real.log (contourSurrogate n b c d x))) y =
      1 / (2 * c ^ 2) + 1 / (y - 1) ^ 2 + (n : ℝ) / (b + y) ^ 2 := by
  refine ((hasDerivAt_contour_slope n hb hy (d := d) (c := c)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hy] with x hx
  exact (hasDerivAt_log_contour_surrogate n hb hc hx).deriv

/-- The slope is continuous and strictly increasing on the full admissible interval. -/
theorem contour_slope_strictMonoOn (n : ℕ) {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    StrictMonoOn (contourSlope n b c d) (Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
  · exact fun y hy => (hasDerivAt_contour_slope n hb hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro y hy
    rw [(hasDerivAt_contour_slope n hb hy).deriv]
    have h₁ : 0 < y - 1 := sub_pos.mpr hy
    have h₂ : 0 < b + y := by linarith [show 1 < y from hy]
    positivity

/-- The logarithm of the actual surrogate is strictly convex. -/
theorem log_contour_surrogate_strictConvexOn (n : ℕ) {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    StrictConvexOn ℝ (Ioi 1) (fun y => Real.log (contourSurrogate n b c d y)) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 1)
  · exact fun y hy => (hasDerivAt_log_contour_surrogate n hb hc hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hasDerivAt_log_contour_surrogate n hb hc hx).deriv,
      (hasDerivAt_log_contour_surrogate n hb hc hy).deriv]
    exact contour_slope_strictMonoOn n hb hc hx hy hxy

/-- Positive denominators allow a sign change to be bracketed inside `(1, ∞)`. -/
theorem contour_slope_has_root (n : ℕ) {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    ∃ y : ℝ, 1 < y ∧ contourSlope n b c d y = 0 := by
  let m : ℝ := 1 + |d| + 1 / c ^ 2
  let lo : ℝ := 1 + 1 / m
  let hi : ℝ := 2 + 2 * c ^ 2 * (|d| + 1 + n)
  have hm₀ : 0 < m := by dsimp [m]; positivity
  have hm₁ : 1 ≤ m := by
    dsimp [m]
    linarith [abs_nonneg d, show 0 < 1 / c ^ 2 by positivity]
  have hlo : 1 < lo := by dsimp [lo]; linarith [show 0 < 1 / m by positivity]
  have hlo₂ : lo ≤ 2 := by
    dsimp [lo]
    have := (div_le_iff₀ hm₀).2 (by simpa using hm₁ : (1 : ℝ) ≤ 1 * m)
    linarith
  have hhi₂ : 2 ≤ hi := le_add_of_nonneg_right (by positivity)
  have hlow : contourSlope n b c d lo ≤ 0 := by
    have hrecip : 1 / (lo - 1) = m := by
      simp [lo]
    have hquot : lo / (2 * c ^ 2) ≤ 1 / c ^ 2 := by
      calc
        _ ≤ 2 / (2 * c ^ 2) := div_le_div_of_nonneg_right hlo₂ (by positivity)
        _ = _ := by field_simp
    have hn : 0 ≤ (n : ℝ) / (b + lo) := by
      have : 0 < b + lo := by linarith
      positivity
    unfold contourSlope
    rw [hrecip]
    dsimp [m]
    linarith [neg_abs_le d]
  have hhigh : 0 ≤ contourSlope n b c d hi := by
    have h₁ : 0 < hi - 1 := by linarith
    have h₂ : 0 < b + hi := by linarith
    have hs : 1 / (hi - 1) ≤ 1 := (div_le_iff₀ h₁).2 (by linarith)
    have hn : (n : ℝ) / (b + hi) ≤ n := by
      apply (div_le_iff₀ h₂).2
      exact le_mul_of_one_le_right (Nat.cast_nonneg n) (by linarith)
    have hquot : |d| + 1 + n ≤ hi / (2 * c ^ 2) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * c ^ 2)).2
      dsimp [hi]
      linarith
    unfold contourSlope
    linarith [le_abs_self d]
  have hsub : Icc lo hi ⊆ Ioi (1 : ℝ) := fun _ h => hlo.trans_le h.1
  have hcont : ContinuousOn (contourSlope n b c d) (Icc lo hi) :=
    fun y hy => (hasDerivAt_contour_slope n hb (hsub hy)).continuousAt.continuousWithinAt
  obtain ⟨y, hy, heq⟩ :=
    intermediate_value_Icc (hlo₂.trans hhi₂) hcont (show 0 ∈ Icc _ _ from ⟨hlow, hhigh⟩)
  exact ⟨y, hsub hy, heq⟩

/-- Equation (3.7) has a unique solution, and that solution uniquely minimizes (3.6). -/
theorem contour_surrogate_unique_minimizer (n : ℕ) {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    ∃! y : ℝ, 1 < y ∧
      y / (2 * c ^ 2) - d = 1 / (y - 1) + (n : ℝ) / (b + y) ∧
      IsMinOn (contourSurrogate n b c d) (Ioi 1) y := by
  obtain ⟨y, hy, hroot⟩ := contour_slope_has_root n hb hc (d := d)
  have hmono := contour_slope_strictMonoOn n hb hc (d := d)
  have hconv := log_contour_surrogate_strictConvexOn n hb hc (d := d)
  have hd := hasDerivAt_log_contour_surrogate n hb hc hy (d := d)
  have hwithin := hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y)
  have hlog := hconv.convexOn.isMinOn_of_rightDeriv_eq_zero
    (by rwa [interior_Ioi]) (hwithin.trans hroot)
  have hmin : IsMinOn (contourSurrogate n b c d) (Ioi 1) y := fun x hx =>
    (Real.log_le_log_iff (contour_surrogate_pos n hb hy) (contour_surrogate_pos n hb hx)).mp (hlog hx)
  refine ⟨y, ⟨hy, ?_, hmin⟩, ?_⟩
  · unfold contourSlope at hroot
    linarith
  · rintro z ⟨hz, heq, _⟩
    have hzroot : contourSlope n b c d z = 0 := by unfold contourSlope; linarith
    exact hmono.injOn hz hy (hzroot.trans hroot.symm)

/-- Every global minimum on the admissible interval is the stationary minimizer. -/
theorem contour_surrogate_isMinOn_iff (n : ℕ) {b c d y : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hy : 1 < y) :
    IsMinOn (contourSurrogate n b c d) (Ioi 1) y ↔ contourSlope n b c d y = 0 := by
  obtain ⟨z, ⟨hz, hzeq, hzmin⟩, _⟩ := contour_surrogate_unique_minimizer n hb hc (d := d)
  have hzroot : contourSlope n b c d z = 0 := by unfold contourSlope; linarith
  have hlog {w : ℝ} (hw : 1 < w) (hmin : IsMinOn (contourSurrogate n b c d) (Ioi 1) w) :
      IsMinOn (fun x => Real.log (contourSurrogate n b c d x)) (Ioi 1) w :=
    fun x hx => (Real.log_le_log_iff (contour_surrogate_pos n hb hw)
      (contour_surrogate_pos n hb hx)).mpr (hmin hx)
  constructor
  · intro hymin
    have h := (log_contour_surrogate_strictConvexOn n hb hc (d := d)).eq_of_isMinOn
      (hlog hy hymin) (hlog hz hzmin) hy hz
    rwa [h]
  · intro hyroot
    have h := (contour_slope_strictMonoOn n hb hc (d := d)).injOn hy hz
      (hyroot.trans hzroot.symm)
    rwa [h]

end Qatlib.Papers.CommutLCHS26.MainResults
