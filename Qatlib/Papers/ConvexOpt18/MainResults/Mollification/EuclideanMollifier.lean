/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Euclidean mollification of convex objectives

[ChakrabartiChildsLiWu2020], Proposition 2.1 and Lemma A.2, use a smooth, nonnegative
radial kernel of mass one, supported in the Euclidean ball of radius δ.
We construct the kernel of equation (2.11) and prove the smoothness, convexity,
Lipschitz and uniform approximation properties of its convolution (2.12).
These are analytic facts about the true Euclidean norm and Lebesgue volume.
The quantum gradient algorithm and its query and gate bounds are outside this module.

[Fixed source, arXiv:1809.01731v3](https://arxiv.org/abs/1809.01731v3)
-/

public noncomputable section

open ContinuousLinearMap Function MeasureTheory Metric Set
open scoped Convolution ContDiff NNReal

namespace Qatlib.Papers.ConvexOpt18.MainResults

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The radial exponential in equation (2.11), before division by its total mass. -/
private def radialBump (δ : ℝ) (x : E) : ℝ :=
  expNegInvGlue (1 - ‖x‖ ^ 2 / δ ^ 2)

/-- The radial exponential vanishes smoothly at the sphere and outside it. -/
private theorem radial_bump_cont_diff (δ : ℝ) : ContDiff ℝ ∞ (radialBump (n := n) δ) := by
  change ContDiff ℝ ∞ (expNegInvGlue ∘ fun x : E => 1 - ‖x‖ ^ 2 / δ ^ 2)
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

/-- At positive radius, the support of the radial exponential lies inside the open ball. -/
private theorem radial_bump_support {δ : ℝ} (hδ : 0 < δ) :
    support (radialBump (n := n) δ) ⊆ ball 0 δ := by
  intro x hx
  rw [mem_ball_zero_iff]
  by_contra! h
  exact hx (expNegInvGlue.zero_of_nonpos (by
    have hsq : δ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
    have hdiv := (le_div_iff₀ (sq_pos_of_pos hδ)).2 (by simpa using hsq : 1 * δ ^ 2 ≤ ‖x‖ ^ 2)
    linarith))

/-- The support closure is contained in a compact closed Euclidean ball. -/
private theorem radial_bump_compact {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (radialBump (n := n) δ) :=
  (isCompact_closedBall (0 : E) δ).of_isClosed_subset isClosed_closure
    (closure_minimal ((radial_bump_support hδ).trans ball_subset_closedBall) isClosed_closedBall)

/-- The positive-width kernel's normalizing constant is strictly positive. -/
private theorem radial_bump_integral_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ x : E, radialBump δ x := by
  have hc := (radial_bump_cont_diff (n := n) δ).continuous
  exact integral_pos_of_integrable_nonneg_nonzero hc (hc.integrable_of_hasCompactSupport
    (radial_bump_compact hδ)) (fun x => expNegInvGlue.nonneg _)
    (x := 0) (by simp [radialBump])

/-- The normalized Euclidean mollifier of equation (2.11). -/
def radialMollifier (δ : ℝ) (x : E) : ℝ :=
  radialBump δ x / ∫ z : E, radialBump δ z

/-- The mollification of an objective by the width-δ radial mollifier. -/
def mollify (δ : ℝ) (f : E → ℝ) : E → ℝ :=
  radialMollifier δ ⋆[lsmul ℝ ℝ, volume] f

/-- The normalized radial kernel is nonnegative, supported in the radius-δ ball, and
has Lebesgue integral one for every positive width δ. -/
theorem radial_mollifier_normalized {δ : ℝ} (hδ : 0 < δ) :
    (∀ x : E, 0 ≤ radialMollifier δ x) ∧
      support (radialMollifier (n := n) δ) ⊆ ball 0 δ ∧
      (∫ x : E, radialMollifier δ x) = 1 := by
  have hi := radial_bump_integral_pos (n := n) hδ
  refine ⟨fun _ => div_nonneg (expNegInvGlue.nonneg _) hi.le, ?_, ?_⟩
  · intro x hx
    exact radial_bump_support hδ (show radialBump δ x ≠ 0 from by
      intro hz
      exact hx (by simp [radialMollifier, hz]))
  · simp only [radialMollifier, integral_div, div_self hi.ne']

/-- The normalized kernel has compact support. -/
private theorem radial_mollifier_compact {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (radialMollifier (n := n) δ) :=
  (isCompact_closedBall (0 : E) δ).of_isClosed_subset isClosed_closure
    (closure_minimal ((radial_mollifier_normalized hδ).2.1.trans ball_subset_closedBall)
      isClosed_closedBall)

/-- Normalizing the radial exponential by a constant preserves its smoothness. -/
private theorem radial_mollifier_cont_diff (δ : ℝ) :
    ContDiff ℝ ∞ (radialMollifier (n := n) δ) := by
  unfold radialMollifier
  exact (radial_bump_cont_diff δ).div_const _

/-- Convolving a continuous objective with the radial kernel gives an infinitely differentiable
function, as in Proposition 2.1(i). -/
theorem mollify_cont_diff {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (mollify δ f) := by
  let : (volume : Measure E).IsNegInvariant :=
    ⟨by simpa only [Measure.neg_def, LinearIsometryEquiv.coe_neg] using
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving.map_eq⟩
  exact (radial_mollifier_compact hδ).contDiff_convolution_left (lsmul ℝ ℝ)
    (radial_mollifier_cont_diff δ) hf.locallyIntegrable

/-- Each translated objective is integrable when weighted by the compactly supported kernel. -/
private theorem integrable_mollify_integrand {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ}
    (hf : Continuous f) (x : E) : Integrable (fun t => radialMollifier δ t * f (x - t)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (radial_mollifier_cont_diff δ).continuous.mul
      (hf.comp (continuous_const.sub continuous_id') :
        Continuous (fun t : E => f (x - t)))
  · exact (radial_mollifier_compact hδ).mono fun t ht hz => ht (by simp [hz])

/-- A nonnegative average of translates of a continuous convex objective is convex,
as in Proposition 2.1(ii). -/
theorem mollify_convex_on {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} (hf : Continuous f)
    (hc : ConvexOn ℝ univ f) : ConvexOn ℝ univ (mollify δ f) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [mollify, convolution_lsmul, smul_eq_mul]
  have hx := integrable_mollify_integrand hδ hf x
  have hy := integrable_mollify_integrand hδ hf y
  rw [← integral_const_mul a, ← integral_const_mul b, ← integral_add (hx.const_mul a) (hy.const_mul b)]
  refine integral_mono (integrable_mollify_integrand hδ hf _) ((hx.const_mul a).add (hy.const_mul b))
    fun t => ?_
  have heq : a • x + b • y - t = a • (x - t) + b • (y - t) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (hc.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab)
    ((radial_mollifier_normalized hδ).1 t)
  simpa [smul_eq_mul, mul_add, mul_left_comm] using h

/-- Mollification preserves every uniform displacement bound on objective differences.
This includes the Euclidean Lipschitz bound and the coordinate sup-norm bound in (2.2)
at the same constant, as required in Proposition 2.1(iii). -/
theorem mollify_abs_sub_le {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} (hf : Continuous f)
    {bound : E → ℝ} (hbound : ∀ x y, |f x - f y| ≤ bound (x - y)) :
    ∀ x y, |mollify δ f x - mollify δ f y| ≤ bound (x - y) := by
  intro x y
  have hx := integrable_mollify_integrand hδ hf x
  have hy := integrable_mollify_integrand hδ hf y
  obtain ⟨hn, _, hm⟩ := radial_mollifier_normalized (n := n) hδ
  simp only [← Real.norm_eq_abs, mollify, convolution_lsmul, smul_eq_mul]
  rw [← integral_sub hx hy]
  calc
    _ ≤ ∫ t, ‖radialMollifier δ t * f (x - t) - radialMollifier δ t * f (y - t)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, radialMollifier δ t * bound (x - y) := by
      refine integral_mono (hx.sub hy).norm ((integrable_of_integral_eq_one hm).mul_const _) ?_
      intro t
      dsimp only
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hn t)]
      apply mul_le_mul_of_nonneg_left _ (hn t)
      simpa only [Real.norm_eq_abs, sub_sub_sub_cancel_right] using hbound (x - t) (y - t)
    _ = _ := by rw [integral_mul_const, hm, one_mul]

/-- At every point the mollification differs from a Euclidean L-Lipschitz objective
by at most Lδ, as in Proposition 2.1(iv). -/
theorem mollify_uniform_error {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith L f) : ∀ x, |mollify δ f x - f x| ≤ (L : ℝ) * δ := by
  intro x
  obtain ⟨hn, hs, hm⟩ := radial_mollifier_normalized (n := n) hδ
  rw [← Real.dist_eq, mollify]
  refine dist_convolution_le (by positivity) hs hn hm hf.continuous.aestronglyMeasurable ?_
  intro y hy
  exact (hf.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le L.coe_nonneg)

end Qatlib.Papers.ConvexOpt18.MainResults
