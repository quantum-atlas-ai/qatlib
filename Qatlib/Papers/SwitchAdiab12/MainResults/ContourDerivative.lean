/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.ContourFormula
public import Qatlib.Papers.SwitchAdiab12.MainResults.ProjectionSmooth

@[expose] public section

/-!
# The projection derivative with positive orientation

For the resolvent (H − z)⁻¹, the corrected (III.3) in
[ElgartHagedorn2012SwitchAdiab] uses a positive coefficient. Applying
Cauchy's derivative formula to the regularized integrand avoids any
differentiation of a moving circle.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Complex Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : (E →L[ℂ] E)} {e g : ℝ}

/-- The integral of two source resolvents with any bounded insertion X,
divided by 2πi, is minus the sum of the two mixed reduced-inverse products. -/
theorem Isolated.contour_sandwich (h : Isolated H e g) (X : (E →L[ℂ] E)) :
    (2 * (Real.pi : ℂ) * I)⁻¹ •
      (∮ z in C((e : ℂ), g / 2), sourceResolvent H z * X * sourceResolvent H z) =
      -(reduced H e * X * proj H e) - proj H e * X * reduced H e := by
  let F (z : ℂ) := (z - (e : ℂ)) • regularPart H e z - proj H e
  let G (z : ℂ) := F z * X * F z
  have hd : DifferentiableOn ℂ F (closedBall (e : ℂ) (g / 2)) :=
    (((differentiableOn_id.sub (differentiableOn_const _)).smul
      h.regular_on_disk).sub (differentiableOn_const _))
  have hdg : DifferentiableOn ℂ G (closedBall (e : ℂ) (g / 2)) :=
    (hd.mul (differentiableOn_const _)).mul hd
  have hf : F e = -proj H e := by simp [F]
  have hr := h.regular_on_disk.differentiableAt (closedBall_mem_nhds _ (half_pos h.positive))
  have hfd : HasDerivAt F (reduced H e) (e : ℂ) := by
    have ht := (((hasDerivAt_id' (e : ℂ)).sub_const (e : ℂ)).smul
      hr.hasDerivAt).sub_const (proj H e)
    simpa only [sub_self, zero_smul, one_smul, zero_add, add_zero, regularPart,
      sub_zero, Ring.inverse_one, mul_one] using! ht
  have hgd : deriv G e = -(reduced H e * X * proj H e) - proj H e * X * reduced H e := by
    have ht := ((hfd.mul_const X).mul hfd).deriv
    simpa only [hf, mul_neg, neg_mul, sub_eq_add_neg] using! ht
  have he : (∮ z in C((e : ℂ), g / 2), sourceResolvent H z * X * sourceResolvent H z) =
      (∮ z in C((e : ℂ), g / 2), (1 / (z - (e : ℂ)) ^ 2) • G z) := by
    refine circleIntegral.integral_congr (half_pos h.positive).le fun z hz => ?_
    have hn : z - (e : ℂ) ≠ 0 :=
      norm_pos_iff.mp ((mem_sphere_iff_norm.mp hz).symm ▸ half_pos h.positive)
    have hx : sourceResolvent H z = (z - (e : ℂ))⁻¹ • F z := by
      unfold F
      rw [h.pole_decomposition (mem_sphere_iff_norm.mp hz), smul_sub, inv_smul_smul₀ hn]
    unfold G
    rw [hx, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, one_div, ← inv_pow, sq]
  rw [he, hdg.deriv_eq_smul_circleIntegral (half_pos h.positive), hgd,
    inv_smul_smul₀ (by simp)]

/-- The positive contour with the insertion Ḣ gives the derivative of P.
This sign corresponds to the convention (H − z)⁻¹ and positive orientation. -/
theorem Branch.contour_derivative (A : Branch E) (s : ℝ) :
    HasDerivAt A.P ((2 * (Real.pi : ℂ) * I)⁻¹ •
      (∮ z in C((A.energy s : ℂ), A.gap / 2),
        sourceResolvent (A.H s) z * deriv A.H s * sourceResolvent (A.H s) z)) s := by
  rw [(A.isolated s).contour_sandwich]
  exact A.projection_derivative s

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
