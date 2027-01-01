/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.ResolventPole
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!
# The two Cauchy integrals for a switching Hamiltonian

Equations (II.3) and (III.2) of [ElgartHagedorn2012SwitchAdiab] use
the same resolvent (H − z)⁻¹. With positively oriented circles the
first formula has the stated sign, and the second requires a minus.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Isolated

open Metric Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : (E →L[ℂ] E)} {e g : ℝ}

private theorem evaluate (h : Isolated H e g) (F G : ℂ → (E →L[ℂ] E))
    (hd : DifferentiableOn ℂ F (closedBall (e : ℂ) (g / 2)))
    (he : ∀ z : ℂ, ‖z - (e : ℂ)‖ = g / 2 → G z = (z - (e : ℂ))⁻¹ • F z) :
    (2 * (Real.pi : ℂ) * I)⁻¹ • (∮ z in C((e : ℂ), g / 2), G z) = F e := by
  have ht : (∮ z in C((e : ℂ), g / 2), G z) =
      (∮ z in C((e : ℂ), g / 2), (z - (e : ℂ))⁻¹ • F z) :=
    circleIntegral.integral_congr (half_pos h.positive).le fun z hz =>
      he z (mem_sphere_iff_norm.mp hz)
  rw [ht, hd.circleIntegral_sub_inv_smul (mem_ball_self (half_pos h.positive)),
    inv_smul_smul₀ (by simp)]

/-- The positively oriented integral in (III.2), divided by 2πi, gives the
negative spectral projection for the resolvent (H − z)⁻¹. -/
theorem contour_projection (h : Isolated H e g) :
    (2 * (Real.pi : ℂ) * I)⁻¹ •
      (∮ z in C((e : ℂ), g / 2), sourceResolvent H z) = -proj H e := by
  let F (z : ℂ) := (z - (e : ℂ)) • regularPart H e z - proj H e
  have hd : DifferentiableOn ℂ F (closedBall (e : ℂ) (g / 2)) :=
    (((differentiableOn_id.sub (differentiableOn_const _)).smul
      h.regular_on_disk).sub (differentiableOn_const _))
  have hf : F e = -proj H e := by simp [F]
  refine (h.evaluate F (sourceResolvent H) hd ?_).trans hf
  intro z hz
  have hn : z - (e : ℂ) ≠ 0 := norm_pos_iff.mp (hz.symm ▸ half_pos h.positive)
  unfold F
  rw [h.pole_decomposition hz, smul_sub, inv_smul_smul₀ hn]

/-- For an isolated spectral value the sign in (III.2) cannot hold on the
positive circle. Its projection has norm one, even at infinite multiplicity. -/
theorem contour_sign (h : Isolated H e g) :
    (2 * (Real.pi : ℂ) * I)⁻¹ •
      (∮ z in C((e : ℂ), g / 2), sourceResolvent H z) ≠ proj H e := by
  rw [h.contour_projection]
  intro he
  have hs : (2 : ℂ) • proj H e = 0 := by
    rw [two_smul]
    nth_rw 1 [← he]
    exact neg_add_cancel _
  have hz : proj H e = 0 := (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have hn := h.proj_norm
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

/-- The contour in (II.3), with factor 1/(2π), gives i times the exact
off-diagonal reduced-inverse expression. The insertion X is arbitrary. -/
theorem contour_commutator (h : Isolated H e g) (X : (E →L[ℂ] E)) :
    (2 * (Real.pi : ℂ))⁻¹ • (∮ z in C((e : ℂ), g / 2),
      sourceResolvent H z * (proj H e * X - X * proj H e) * sourceResolvent H z) =
      I • (reduced H e * X * proj H e - proj H e * X * reduced H e) := by
  let F (z : ℂ) := regularPart H e z * X * proj H e - proj H e * X * regularPart H e z
  let G (z : ℂ) := sourceResolvent H z * (proj H e * X - X * proj H e) * sourceResolvent H z
  have hd : DifferentiableOn ℂ F (closedBall (e : ℂ) (g / 2)) :=
    ((h.regular_on_disk.mul (differentiableOn_const _)).mul (differentiableOn_const _)).sub
      ((differentiableOn_const _).mul h.regular_on_disk)
  have hx : (2 * (Real.pi : ℂ))⁻¹ = I * (2 * (Real.pi : ℂ) * I)⁻¹ := by
    rw [mul_inv_rev _ I, ← mul_assoc, mul_inv_cancel₀ I_ne_zero, one_mul]
  rw [hx, mul_smul, h.evaluate F G hd]
  · simp [F, regularPart]
  intro z hz
  obtain ⟨hl, hr⟩ := h.pole_on_proj hz
  unfold F G
  rw [mul_sub, sub_mul, ← mul_assoc (sourceResolvent H z) (proj H e), hl,
    mul_assoc (sourceResolvent H z) (X * proj H e), mul_assoc X, hr,
    neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, mul_neg, mul_neg, mul_smul_comm,
    mul_smul_comm, neg_sub_neg, ← smul_sub, h.pole_decomposition hz,
    sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
    ← mul_assoc (proj H e), sub_sub_sub_cancel_right]

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Isolated
