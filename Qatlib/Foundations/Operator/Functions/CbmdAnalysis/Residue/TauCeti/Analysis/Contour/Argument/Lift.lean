/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Qatlib Contributors

Adapted from https://github.com/TauCetiProject/TauCeti@3780371c
-/

module

public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Residue.TauCeti.CBMDCompat

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.UnitInterval
public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Residue.TauCeti.Analysis.Contour.Curve.Distance

@[expose] public section

/-!
# Continuous argument lifts along curves

This module constructs continuous real argument lifts for curves avoiding a point by
partitioning the parameter interval and summing logarithms of `segRatio`. It also lifts
circle-valued curves and proves the one-turn monotonicity alternative for simple closed circle
parametrizations, supporting contour arguments for [WangEtAl2026].

## Main statements

* `exists_continuousOn_arg_lift_with_partition`: an explicit partition-based argument lift.
* `exists_continuousOn_circleMap_comp_eqOn`: a continuous angular parametrization of
  circle-valued curves.

## References

* [Wang et al., 2026][WangEtAl2026]
-/

set_option backward.isDefEq.respectTransparency false

namespace Qatlib.Foundations.CbmdAnalysis.Residue

section

noncomputable section

open Set

namespace TauCeti.Contour

/-- A continuous curve on a compact interval avoiding `w` has a positive distance lower bound
and a uniform modulus keeping nearby curve values within half that bound. -/
private theorem exists_uniform_modulus_avoiding {γ : ℝ → ℂ} {w : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (h_avoid : ∀ t ∈ Icc a b, γ t ≠ w) :
    ∃ δ' > 0, ∃ ρ > 0, (∀ t ∈ Icc a b, ρ ≤ ‖γ t - w‖) ∧
      ∀ t s, t ∈ Icc a b → s ∈ Icc a b → |t - s| < δ' →
        ‖γ t - γ s‖ < ρ / 2 := by

  obtain ⟨ρ, hρ_pos, h_dist_lb⟩ := exists_curve_dist_lower_bound
    (by rw [Set.uIcc_of_le hab]; exact hγ) (by rw [Set.uIcc_of_le hab]; exact h_avoid)
  rw [Set.uIcc_of_le hab] at h_dist_lb

  have h_unif : UniformContinuousOn γ (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at h_unif
  obtain ⟨δ', hδ'_pos, h_unif⟩ := h_unif (ρ / 2) (by linarith)
  refine ⟨δ', hδ'_pos, ρ, hρ_pos, h_dist_lb, ?_⟩
  intro t s ht hs h_dist
  rw [← Complex.dist_eq]
  exact h_unif t ht s hs (by rwa [Real.dist_eq])

/-- The parameter clamped to the closed segment by `max s_j (min t s_jp1)`. -/
private def segClamp (s_j s_jp1 t : ℝ) : ℝ := max s_j (min t s_jp1)

/-- Clamping a real parameter to a fixed segment is continuous. -/
@[fun_prop]
private theorem segClamp_continuous (s_j s_jp1 : ℝ) :
    Continuous (segClamp s_j s_jp1) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- For ordered endpoints, the clamped parameter belongs to their closed interval. -/
private theorem segClamp_mem_Icc (s_j s_jp1 t : ℝ) (h : s_j ≤ s_jp1) :
    segClamp s_j s_jp1 t ∈ Icc s_j s_jp1 := by
  refine ⟨le_max_left _ _, ?_⟩
  unfold segClamp
  rcases le_total t s_jp1 with ht | ht
  · simpa [min_eq_left ht] using max_le h ht
  · rw [min_eq_right ht, max_le_iff]; exact ⟨h, le_rfl⟩

/-- A parameter at or below the left endpoint clamps to that endpoint. -/
private theorem segClamp_eq_left {s_j s_jp1 t : ℝ} (ht : t ≤ s_j) :
    segClamp s_j s_jp1 t = s_j := by
  rw [segClamp, max_eq_left ((min_le_left t s_jp1).trans ht)]

/-- A parameter between the endpoints is unchanged by clamping. -/
private theorem segClamp_eq_self {s_j s_jp1 t : ℝ} (ht_lo : s_j ≤ t) (ht_hi : t ≤ s_jp1) :
    segClamp s_j s_jp1 t = t := by
  rw [segClamp, min_eq_left ht_hi, max_eq_right ht_lo]

/-- For ordered endpoints, a parameter at or above the right endpoint clamps to that endpoint. -/
private theorem segClamp_eq_right {s_j s_jp1 t : ℝ} (h : s_j ≤ s_jp1) (ht : s_jp1 ≤ t) :
    segClamp s_j s_jp1 t = s_jp1 := by
  rw [segClamp, min_eq_right ht, max_eq_right h]

/-- The ratio of the curve displacement from `w` at the clamped parameter to its displacement at
the segment's left endpoint. -/
noncomputable def segRatio (γ : ℝ → ℂ) (w : ℂ) (s_j s_jp1 t : ℝ) : ℂ :=
  (γ (max s_j (min t s_jp1)) - w) / (γ s_j - w)

private theorem segRatio_eq_clamped (γ : ℝ → ℂ) (w : ℂ) (s_j s_jp1 t : ℝ) :
    segRatio γ w s_j s_jp1 t = (γ (segClamp s_j s_jp1 t) - w) / (γ s_j - w) := rfl

/-- The segment ratio is one before the left endpoint when its denominator is nonzero. -/
theorem segRatio_eq_one_of_le {γ : ℝ → ℂ} {w : ℂ} {s_j s_jp1 t : ℝ}
    (ht : t ≤ s_j) (h_ne : γ s_j - w ≠ 0) :
    segRatio γ w s_j s_jp1 t = 1 := by
  rw [segRatio_eq_clamped, segClamp_eq_left ht, div_self h_ne]

/-- On the segment, `segRatio` equals `(γ t - w) / (γ s_j - w)`. -/
theorem segRatio_eq_div_of_mem_Icc {γ : ℝ → ℂ} {w : ℂ} {s_j s_jp1 t : ℝ}
    (ht : t ∈ Set.Icc s_j s_jp1) :
    segRatio γ w s_j s_jp1 t = (γ t - w) / (γ s_j - w) := by
  rw [segRatio_eq_clamped, segClamp_eq_self ht.1 ht.2]

/-- After the right endpoint, the segment ratio equals the ratio of the endpoint displacements. -/
theorem segRatio_eq_endpoint_div_of_le {γ : ℝ → ℂ} {w : ℂ} {s_j s_jp1 t : ℝ}
    (h : s_j ≤ s_jp1) (ht : s_jp1 ≤ t) :
    segRatio γ w s_j s_jp1 t = (γ s_jp1 - w) / (γ s_j - w) := by
  rw [segRatio_eq_clamped, segClamp_eq_right h ht]

/-- A sufficiently short segment has every clamped ratio within distance `1 / 2` of one under
the uniform distance and continuity bounds. -/
private theorem segRatio_mem_ball_one {γ : ℝ → ℂ} {w : ℂ} {a b δ' ρ : ℝ} (hρ_pos : 0 < ρ)
    (h_dist_lb : ∀ t ∈ Icc a b, ρ ≤ ‖γ t - w‖) (h_unif : ∀ t s : ℝ, t ∈ Icc a b → s ∈ Icc a b →
      |t - s| < δ' → ‖γ t - γ s‖ < ρ / 2)
    {s_j s_jp1 : ℝ} (hsj : s_j ∈ Icc a b) (hsjp1 : s_jp1 ∈ Icc a b)
    (h_le : s_j ≤ s_jp1) (h_mesh : s_jp1 - s_j < δ') (t : ℝ) :
    ‖segRatio γ w s_j s_jp1 t - 1‖ < 1 / 2 := by
  have h_clamp_mem : segClamp s_j s_jp1 t ∈ Icc s_j s_jp1 :=
    segClamp_mem_Icc s_j s_jp1 t h_le
  have h_clamp_in : segClamp s_j s_jp1 t ∈ Icc a b :=
    ⟨hsj.1.trans h_clamp_mem.1, h_clamp_mem.2.trans hsjp1.2⟩
  have h_dist : |segClamp s_j s_jp1 t - s_j| < δ' := by
    have h_nn : 0 ≤ segClamp s_j s_jp1 t - s_j := by linarith [h_clamp_mem.1]
    rw [abs_of_nonneg h_nn]; linarith [h_clamp_mem.2]
  have h_lb : ρ ≤ ‖γ s_j - w‖ := h_dist_lb _ hsj
  have h_pos : 0 < ‖γ s_j - w‖ := hρ_pos.trans_le h_lb
  have h_ne : γ s_j - w ≠ 0 := norm_pos_iff.mp h_pos
  simp_rw [segRatio_eq_clamped]
  have h_rewrite : (γ (segClamp s_j s_jp1 t) - w) / (γ s_j - w) - 1 =
      (γ (segClamp s_j s_jp1 t) - γ s_j) / (γ s_j - w) := by
    rw [div_sub_one h_ne, sub_sub_sub_cancel_right]
  rw [h_rewrite, norm_div, div_lt_iff₀ h_pos]
  calc ‖γ (segClamp s_j s_jp1 t) - γ s_j‖
      < ρ / 2 := h_unif _ _ h_clamp_in hsj h_dist
    _ ≤ ‖γ s_j - w‖ / 2 := by linarith
    _ = 1 / 2 * ‖γ s_j - w‖ := by ring

/-- The clamped segment ratio is continuous on the ambient interval when the curve is continuous
there. -/
private theorem continuousOn_segRatio {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    {w : ℂ} {s_j s_jp1 : ℝ} (hsj : s_j ∈ Icc a b) (hsjp1 : s_jp1 ∈ Icc a b) (h_le : s_j ≤ s_jp1) :
    ContinuousOn (fun t ↦ segRatio γ w s_j s_jp1 t) (Icc a b) := by
  simp_rw [segRatio_eq_clamped]
  refine ContinuousOn.div_const ?_ _
  refine ContinuousOn.sub ?_ continuousOn_const
  refine hγ.comp (segClamp_continuous s_j s_jp1).continuousOn ?_
  intro t _
  exact ⟨hsj.1.trans (segClamp_mem_Icc s_j s_jp1 t h_le).1,
    (segClamp_mem_Icc s_j s_jp1 t h_le).2.trans hsjp1.2⟩

/-- Under the uniform distance and mesh bounds, every clamped segment ratio lies in the complex
slit plane. -/
private theorem segRatio_mem_slitPlane {γ : ℝ → ℂ} {w : ℂ} {a b δ' ρ : ℝ} (hρ_pos : 0 < ρ)
    (h_dist_lb : ∀ t ∈ Icc a b, ρ ≤ ‖γ t - w‖) (h_unif : ∀ t s : ℝ, t ∈ Icc a b → s ∈ Icc a b →
      |t - s| < δ' → ‖γ t - γ s‖ < ρ / 2)
    {s_j s_jp1 : ℝ} (hsj : s_j ∈ Icc a b) (hsjp1 : s_jp1 ∈ Icc a b)
    (h_le : s_j ≤ s_jp1) (h_mesh : s_jp1 - s_j < δ') (t : ℝ) :
    segRatio γ w s_j s_jp1 t ∈ Complex.slitPlane :=
  Complex.ball_one_subset_slitPlane <| by
    rw [Metric.mem_ball, Complex.dist_eq]
    exact (segRatio_mem_ball_one hρ_pos h_dist_lb h_unif hsj hsjp1 h_le h_mesh t).trans
      (by norm_num)

/-- A finite product of successive ratios of nonzero complex values telescopes to the final
value divided by the initial value. -/
private lemma prod_range_div_complex (a : ℕ → ℂ) (k : ℕ) (ha : ∀ j ≤ k, a j ≠ 0) :
    ∏ j ∈ Finset.range k, (a (j + 1) / a j) = a k / a 0 := by
  classical
  set u : ℕ → ℂˣ := fun j ↦ if h : a j = 0 then 1 else Units.mk0 (a j) h with hu_def
  have hu : ∀ j ≤ k, (u j : ℂ) = a j := by
    intro j hj; simp only [hu_def, dite_eq_right (ha j hj), Units.val_mk0]
  have hstep : ∏ j ∈ Finset.range k, (a (j + 1) / a j)
      = ((∏ j ∈ Finset.range k, u (j + 1) / u j : ℂˣ) : ℂ) := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Units.val_div_eq_div_val, hu (j + 1) hj, hu j hj.le]
  rw [hstep, Finset.prod_range_div u k, Units.val_div_eq_div_val, hu k le_rfl,
    hu 0 (Nat.zero_le k)]

/-- The product of all clamped segment ratios equals the displacement ratio at a parameter lying
in one of the partition segments. -/
private theorem prod_segRatio_telescope {γ : ℝ → ℂ} {w : ℂ} {N : ℕ} {s : ℕ → ℝ}
    (hs_mono : Monotone s) (h_avoid : ∀ j < N, γ (s j) - w ≠ 0)
    {t : ℝ} {k : ℕ} (hk : k < N) (hk_lo : s k ≤ t) (hk_hi : t ≤ s (k + 1)) :
    ∏ j ∈ Finset.range N, segRatio γ w (s j) (s (j + 1)) t = (γ t - w) / (γ (s 0) - w) := by

  rw [Finset.range_eq_Ico, ← Finset.prod_Ico_consecutive _ (Nat.zero_le (k + 1)) hk,
      ← Finset.range_eq_Ico]

  have h_ico_eq_one : ∀ j ∈ Finset.Ico (k + 1) N,
      segRatio γ w (s j) (s (j + 1)) t = 1 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    refine segRatio_eq_one_of_le ?_ (h_avoid j hj.2)
    exact hk_hi.trans (hs_mono hj.1)
  rw [Finset.prod_congr rfl h_ico_eq_one, Finset.prod_const_one, mul_one]

  rw [Finset.prod_range_succ]

  have h_range_k_eq : ∀ j ∈ Finset.range k,
      segRatio γ w (s j) (s (j + 1)) t = (γ (s (j + 1)) - w) / (γ (s j) - w) := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine segRatio_eq_endpoint_div_of_le (hs_mono (Nat.le_succ _)) ?_
    exact (hs_mono (Nat.succ_le_of_lt hj)).trans hk_lo
  rw [Finset.prod_congr rfl h_range_k_eq]

  rw [segRatio_eq_div_of_mem_Icc ⟨hk_lo, hk_hi⟩]

  rw [prod_range_div_complex (fun j ↦ γ (s j) - w) k
        (fun j hj ↦ h_avoid j (lt_of_le_of_lt hj hk))]

  rw [div_mul_div_comm, mul_comm (γ (s k) - w) (γ t - w),
      mul_div_mul_right _ _ (h_avoid k hk)]

/-- The imaginary part of the logarithm of a clamped segment ratio is continuous under the
distance and mesh bounds. -/
private theorem continuousOn_im_log_segRatio {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) {w : ℂ} {δ' ρ : ℝ} (hρ_pos : 0 < ρ)
    (h_dist_lb : ∀ t ∈ Icc a b, ρ ≤ ‖γ t - w‖) (h_unif : ∀ t s : ℝ, t ∈ Icc a b → s ∈ Icc a b →
      |t - s| < δ' → ‖γ t - γ s‖ < ρ / 2)
    {s_j s_jp1 : ℝ} (hsj : s_j ∈ Icc a b) (hsjp1 : s_jp1 ∈ Icc a b)
    (h_le : s_j ≤ s_jp1) (h_mesh : s_jp1 - s_j < δ') :
    ContinuousOn (fun t ↦ (Complex.log (segRatio γ w s_j s_jp1 t)).im)
      (Icc a b) := by
  refine Complex.continuous_im.comp_continuousOn ?_
  exact (continuousOn_segRatio hγ hsj hsjp1 h_le).clog
    fun t _ ↦ segRatio_mem_slitPlane hρ_pos h_dist_lb h_unif hsj hsjp1 h_le h_mesh t

/-- A nonzero complex number divided by its norm is the exponential of its argument times
`Complex.I`. -/
theorem div_norm_eq_exp_arg_mul_I {w : ℂ} (hw : w ≠ 0) :
    w / (‖w‖ : ℂ) = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

/-- Real representatives of the same angle have equal complex exponentials after multiplication
by `Complex.I`. -/
theorem exp_mul_I_congr_angle {x y : ℝ} (h : (x : Real.Angle) = (y : Real.Angle)) :
    Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
  have hcircle := congrArg (fun z : Circle => (z : ℂ)) (congrArg Real.Angle.toCircle h)
  simpa only [Real.Angle.toCircle_coe, Circle.coe_exp] using hcircle

/-- For nonzero `z`, exponentiating `Complex.I` times the imaginary part of its logarithm gives
`z / ‖z‖`. -/
private lemma exp_I_log_im_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * ((Complex.log z).im : ℂ)) = z / (‖z‖ : ℂ) := by
  rw [Complex.log_im, mul_comm, ← div_norm_eq_exp_arg_mul_I hz]

/-- A product of nonzero complex factors has polar angle given by the initial argument plus the
sum of the factors' logarithmic imaginary parts. -/
private lemma polar_form_of_prod {N : ℕ} {z0 : ℂ} {zs : ℕ → ℂ} {z : ℂ}
    (hz0 : z0 ≠ 0) (hzs : ∀ j ∈ Finset.range N, zs j ≠ 0)
    (hprod : z0 * ∏ j ∈ Finset.range N, zs j = z) :
    z = (‖z‖ : ℂ) * Complex.exp (Complex.I *
      ((Complex.arg z0 + ∑ j ∈ Finset.range N, (Complex.log (zs j)).im : ℝ) : ℂ)) := by
  have hz : z ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero hz0 (Finset.prod_ne_zero_iff.mpr hzs)
  have h_theta_cast :
      ((Complex.arg z0 + ∑ j ∈ Finset.range N, (Complex.log (zs j)).im : ℝ) : ℂ) =
      (Complex.arg z0 : ℂ) + ∑ j ∈ Finset.range N, ((Complex.log (zs j)).im : ℂ) := by
    push_cast; rfl
  have h_exp_split :
      Complex.exp (Complex.I *
        ((Complex.arg z0 + ∑ j ∈ Finset.range N, (Complex.log (zs j)).im : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (Complex.arg z0 : ℂ)) *
        ∏ j ∈ Finset.range N, Complex.exp (Complex.I * ((Complex.log (zs j)).im : ℂ)) := by
    rw [h_theta_cast, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum]
  have h_arg : Complex.exp (Complex.I * (Complex.arg z0 : ℂ)) = z0 / ((‖z0‖ : ℝ) : ℂ) := by
    rw [← Complex.log_im z0]; exact exp_I_log_im_eq_div_norm hz0
  have h_z_eq : ∀ j ∈ Finset.range N,
      Complex.exp (Complex.I * ((Complex.log (zs j)).im : ℂ)) = zs j / ((‖zs j‖ : ℝ) : ℂ) :=
    fun j hj ↦ exp_I_log_im_eq_div_norm (hzs j hj)
  have h_norm_prod_real : (‖z0‖ : ℝ) * (∏ j ∈ Finset.range N, ‖zs j‖) = ‖z‖ := by
    rw [← Complex.norm_prod, ← norm_mul, hprod]
  have h_norm_ne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [h_exp_split, h_arg, Finset.prod_congr rfl h_z_eq, Finset.prod_div_distrib,
      div_mul_div_comm, ← Complex.ofReal_prod, ← Complex.ofReal_mul, h_norm_prod_real, hprod,
      mul_div_cancel₀ _ h_norm_ne]

/-- Every point between the endpoints of a nonempty monotone partition lies in one of its
consecutive closed segments. -/
private lemma exists_covering_segment {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ} (hmono : Monotone s)
    {t : ℝ} (h_lo : s 0 ≤ t) (h_hi : t ≤ s N) :
    ∃ k, k < N ∧ s k ≤ t ∧ t ≤ s (k + 1) := by
  classical
  set k := Nat.findGreatest (fun j ↦ s j ≤ t) N with hk_def
  have hk_le : k ≤ N := Nat.findGreatest_le N
  have hk_spec : s k ≤ t := Nat.findGreatest_spec (P := fun j ↦ s j ≤ t) (Nat.zero_le N) h_lo
  rcases lt_or_eq_of_le hk_le with hklt | hkN
  · refine ⟨k, hklt, hk_spec, ?_⟩
    by_contra h_con
    rw [not_le] at h_con
    have h := Nat.le_findGreatest (P := fun j ↦ s j ≤ t) hklt h_con.le
    rw [← hk_def] at h
    omega
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    refine ⟨M, ?_, ?_, h_hi⟩
    · omega
    · have hMk : M ≤ k := by omega
      exact (hmono hMk).trans hk_spec

/-- Every ordered compact interval has a finite nonempty monotone partition with mesh smaller
than any prescribed positive bound. -/
private theorem exists_monotone_partition_mesh_lt {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ (N : ℕ) (s : ℕ → ℝ), 0 < N ∧ s 0 = a ∧ s N = b ∧ Monotone s ∧
      (∀ j ≤ N, s j ∈ Icc a b) ∧ ∀ j, s (j + 1) - s j < δ := by
  have hδ2 : (0 : ℝ) < δ / 2 := half_pos hδ
  obtain ⟨m, hm⟩ := Set.Icc.addNSMul_eq_right hab hδ2
  refine ⟨m + 1, fun j => ↑(Set.Icc.addNSMul hab (δ / 2) j), m.succ_pos, ?_, ?_,
    fun i j hij => Subtype.coe_le_coe.mpr (Set.Icc.monotone_addNSMul hab hδ2.le hij),
    fun j _ => (Set.Icc.addNSMul hab (δ / 2) j).2, fun j => ?_⟩
  · exact Set.Icc.addNSMul_zero hab
  · exact hm (m + 1) (Nat.le_succ m)
  · have hle : (Set.Icc.addNSMul hab (δ / 2) j : ℝ) ≤ Set.Icc.addNSMul hab (δ / 2) (j + 1) :=
      Subtype.coe_le_coe.mpr (Set.Icc.monotone_addNSMul hab hδ2.le (Nat.le_succ j))
    have hbd := Set.Icc.abs_sub_addNSMul_le hab hδ2.le
      (t := Set.Icc.addNSMul hab (δ / 2) (j + 1)) j
      ⟨Set.Icc.monotone_addNSMul hab hδ2.le (Nat.le_succ j), le_refl _⟩
    rw [abs_of_nonneg (by linarith)] at hbd
    linarith

/-- Expresses a curve displacement in polar form using the initial argument and the logarithms
of its clamped partition ratios. -/
private theorem polar_form_of_partition {γ : ℝ → ℂ} {w : ℂ} {N : ℕ} {s : ℕ → ℝ}
    (hs_mono : Monotone s) (hs_avoid : ∀ j < N, γ (s j) - w ≠ 0) {t : ℝ}
    (h_cov_lo : s 0 ≤ t) (h_cov_hi : t ≤ s N) :
    γ t - w = (‖γ t - w‖ : ℂ) * Complex.exp (Complex.I *
      ((Complex.arg (γ (s 0) - w) +
        ∑ j ∈ Finset.range N,
          (Complex.log (segRatio γ w (s j) (s (j + 1)) t)).im : ℝ) : ℂ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rw [le_antisymm h_cov_hi h_cov_lo]
    simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I (γ (s 0) - w)).symm
  have h_avoid_a : γ (s 0) - w ≠ 0 := hs_avoid 0 hN_pos
  obtain ⟨k, hk_lt, hk_lo, hk_hi⟩ := exists_covering_segment hN_pos hs_mono h_cov_lo h_cov_hi
  have h_telescope := prod_segRatio_telescope hs_mono hs_avoid hk_lt hk_lo hk_hi
  have h_prod_eq : (γ (s 0) - w) *
      ∏ j ∈ Finset.range N, segRatio γ w (s j) (s (j + 1)) t = γ t - w := by
    rw [h_telescope, mul_div_cancel₀ _ h_avoid_a]
  rcases eq_or_ne (γ t - w) 0 with h0 | h0
  · simp [h0]

  have hprod_ne : (γ (s 0) - w) *
      ∏ j ∈ Finset.range N, segRatio γ w (s j) (s (j + 1)) t ≠ 0 := by
    rw [h_prod_eq]; exact h0
  exact polar_form_of_prod (zs := fun j ↦ segRatio γ w (s j) (s (j + 1)) t)
    h_avoid_a (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod_ne)) h_prod_eq

/-- A continuous curve avoiding `w` possesses a finite partition whose slit-plane ratios produce
an explicit continuous real argument lift. -/
theorem exists_continuousOn_arg_lift_with_partition {γ : ℝ → ℂ} {w : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (h_avoid : ∀ t ∈ Icc a b, γ t ≠ w) :
    ∃ (N : ℕ) (s : ℕ → ℝ),
      0 < N ∧ s 0 = a ∧ s N = b ∧ Monotone s ∧
      (∀ j ≤ N, s j ∈ Icc a b) ∧
      (∀ j ≤ N, γ (s j) - w ≠ 0) ∧
      (∀ j, j < N → ∀ t ∈ Icc (s j) (s (j + 1)),
        (γ t - w) / (γ (s j) - w) ∈ Complex.slitPlane) ∧
      ContinuousOn
        (fun t ↦ Complex.arg (γ a - w) +
          ∑ j ∈ Finset.range N, (Complex.log (segRatio γ w (s j) (s (j + 1)) t)).im)
        (Icc a b) ∧
      (∀ t ∈ Icc a b, γ t - w = (‖γ t - w‖ : ℂ) * Complex.exp (Complex.I *
        ((Complex.arg (γ a - w) +
          ∑ j ∈ Finset.range N,
            (Complex.log (segRatio γ w (s j) (s (j + 1)) t)).im : ℝ) : ℂ))) := by
  obtain ⟨δ', hδ'_pos, ρ, hρ_pos, h_dist_lb, h_unif⟩ :=
    exists_uniform_modulus_avoiding hab hγ h_avoid
  obtain ⟨N, s, hN_pos, hs_zero, hs_N, hs_mono, hs_in, hs_mesh⟩ :=
    exists_monotone_partition_mesh_lt hab hδ'_pos
  have hs_avoid : ∀ j ≤ N, γ (s j) - w ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr (h_avoid (s j) (hs_in j hj))
  have hs_le : ∀ j, s j ≤ s (j + 1) := fun j ↦ hs_mono (Nat.le_succ _)
  have h_slit : ∀ j, j < N → ∀ t ∈ Icc (s j) (s (j + 1)),
      (γ t - w) / (γ (s j) - w) ∈ Complex.slitPlane := by
    intro j hj t ht
    rw [← segRatio_eq_div_of_mem_Icc ht]
    exact segRatio_mem_slitPlane hρ_pos h_dist_lb h_unif
      (hs_in j hj.le) (hs_in (j + 1) hj) (hs_le j) (hs_mesh j) t
  refine ⟨N, s, hN_pos, hs_zero, hs_N, hs_mono, hs_in, hs_avoid, h_slit, ?_, ?_⟩

  · refine ContinuousOn.add continuousOn_const ?_
    refine continuousOn_finsetSum _ ?_
    intro j hj
    refine continuousOn_im_log_segRatio hγ hρ_pos h_dist_lb h_unif
      (hs_in j (Finset.mem_range.mp hj).le) (hs_in (j + 1) (Finset.mem_range.mp hj))
      (hs_le j) (hs_mesh j)

  · exact fun t ht => by
      simpa [hs_zero] using polar_form_of_partition hs_mono (fun j hj ↦ hs_avoid j hj.le)
        (by rw [hs_zero]; exact ht.1) (by rw [hs_N]; exact ht.2)

end TauCeti.Contour

namespace ContinuousOn

open Metric Real
open scoped Interval

/-- A continuous curve lying on a complex circle over a closed interval has a continuous real
angular parametrization. -/
theorem exists_continuousOn_circleMap_comp_eqOn {γ : ℝ → ℂ} {a b : ℝ} {c : ℂ} {r : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hmaps : MapsTo γ (Icc a b) (sphere c r)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ EqOn (circleMap c r ∘ θ) γ (Icc a b) := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨0, continuousOn_const, fun t ht ↦ ?_⟩
    have hdist : dist (γ t) c = r := hmaps ht
    obtain rfl : r = 0 := le_antisymm hr (hdist ▸ dist_nonneg)
    simpa [circleMap_zero_radius, eq_comm] using hdist
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, by simp [Icc_eq_empty_of_lt hba]⟩
  have havoid (t : ℝ) (ht : t ∈ Icc a b) : γ t ≠ c := by
    intro h
    have := hmaps ht
    rw [h, mem_sphere, dist_self] at this
    exact hr.ne this
  obtain ⟨N, s, -, -, -, -, -, -, -, hcont, hlift⟩ :=
    TauCeti.Contour.exists_continuousOn_arg_lift_with_partition hab hγ havoid
  refine ⟨_, hcont, fun t ht ↦ ?_⟩
  have hnorm : ‖γ t - c‖ = r := by simpa [dist_eq_norm] using hmaps ht
  rw [Function.comp_apply, circleMap, eq_comm, ← sub_eq_iff_eq_add', hlift t ht, hnorm,
    mul_comm Complex.I]

/-- A continuous angle parametrizing a closed circle curve injectively on the half-open interval
is monotone with increase `2π` or antitone with decrease `2π`. -/
theorem monotoneOn_and_eq_add_two_pi_or_antitoneOn_and_eq_add_two_pi {θ : ℝ → ℝ} {a b : ℝ}
    {c : ℂ} {r : ℝ} (hθ : ContinuousOn θ (Icc a b)) (hr : r ≠ 0) (hab : a < b)
    (hinj : InjOn (circleMap c r ∘ θ) (Ico a b))
    (hclosed : circleMap c r (θ a) = circleMap c r (θ b)) :
    (MonotoneOn θ (Icc a b) ∧ θ b = θ a + 2 * π) ∨
      (AntitoneOn θ (Icc a b) ∧ θ a = θ b + 2 * π) := by
  have ha : a ∈ Ico a b := ⟨le_rfl, hab⟩
  have hθinj : InjOn θ (Ico a b) := fun s hs t ht h ↦ hinj hs ht (by simp [h])

  have hturn (t : ℝ) (ht : t ∈ Ico a b) (h : θ t = θ a + 2 * π ∨ θ a = θ t + 2 * π) :
      False := by
    have hta : t = a := hinj ht ha (by
      rcases h with h | h
      · simp [h, periodic_circleMap c r (θ a)]
      · simp [h, periodic_circleMap c r (θ t)])
    subst hta
    rcases h with h | h <;> linarith [Real.pi_pos]

  have hne : θ a ≠ θ b := by
    intro hab'
    set m := (a + b) / 2 with hm_def
    have hm : m ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hθm : θ m ≠ θ a := fun h ↦ hm.1.ne' (hθinj ⟨hm.1.le, hm.2⟩ ha h)
    set v := (θ a + θ m) / 2 with hv_def
    have hva : v ≠ θ a := fun h ↦ hθm (by linarith)
    have hvm : v ≠ θ m := fun h ↦ hθm (by linarith)
    have hv : v ∈ [[θ a, θ m]] := mem_uIcc.2 (by
      rcases le_total (θ a) (θ m) with h | h <;> [left; right] <;> constructor <;> linarith)
    obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc
      (hθ.mono (by rw [uIcc_of_le hm.1.le]; exact Icc_subset_Icc le_rfl hm.2.le)) hv
    obtain ⟨t, ht, htv⟩ := intermediate_value_uIcc
      (hθ.mono (by rw [uIcc_of_le hm.2.le]; exact Icc_subset_Icc hm.1.le le_rfl))
      (show v ∈ [[θ m, θ b]] by rwa [← hab', uIcc_comm])
    rw [uIcc_of_le hm.1.le] at hs
    rw [uIcc_of_le hm.2.le] at ht
    have htb : t ≠ b := by rintro rfl; exact hva (htv.symm.trans hab'.symm)
    have hst : s = t := hθinj ⟨hs.1, hs.2.trans_lt hm.2⟩ ⟨hm.1.le.trans ht.1, ht.2.lt_of_ne htb⟩
      (hsv.trans htv.symm)
    have hsm : s = m := le_antisymm hs.2 (hst ▸ ht.1)
    exact hvm (hsv.symm.trans (congrArg θ hsm))
  have hθinj' : InjOn θ (Icc a b) := by
    rw [← Ico_insert_right hab.le, injOn_insert fun h : b ∈ Ico a b ↦ h.2.false]
    refine ⟨hθinj, ?_⟩
    rintro ⟨t, ht, htb⟩
    exact hne ((congrArg θ (hinj ht ha (by simp [htb, hclosed]))).symm.trans htb)

  rcases hθ.strictMonoOn_of_injOn_Icc' hab.le hθinj' with hmono | hanti
  · refine Or.inl ⟨hmono.monotoneOn, ?_⟩
    have hlt := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
    rcases lt_trichotomy (θ b) (θ a + 2 * π) with h | h | h
    · exact (hne (eq_of_circleMap_eq hr (by rw [abs_lt]; constructor <;> linarith) hclosed)).elim
    · exact h
    · obtain ⟨t, ht, htv⟩ := intermediate_value_Icc hab.le hθ
        (show θ a + 2 * π ∈ Icc (θ a) (θ b) by constructor <;> linarith [Real.pi_pos])
      have htb : t ≠ b := by rintro rfl; linarith
      exact (hturn t ⟨ht.1, ht.2.lt_of_ne htb⟩ (Or.inl htv)).elim
  · refine Or.inr ⟨hanti.antitoneOn, ?_⟩
    have hlt := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
    rcases lt_trichotomy (θ a) (θ b + 2 * π) with h | h | h
    · exact (hne (eq_of_circleMap_eq hr (by rw [abs_lt]; constructor <;> linarith) hclosed)).elim
    · exact h
    · obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' hab.le hθ
        (show θ a - 2 * π ∈ Icc (θ b) (θ a) by constructor <;> linarith [Real.pi_pos])
      have htb : t ≠ b := by rintro rfl; linarith
      exact (hturn t ⟨ht.1, ht.2.lt_of_ne htb⟩ (Or.inr (by linarith))).elim

end ContinuousOn

end

end
end Qatlib.Foundations.CbmdAnalysis.Residue
