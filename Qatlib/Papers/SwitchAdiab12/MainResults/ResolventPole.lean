/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.GapResolvent
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

/-!
# Removing the resolvent pole at an isolated energy

For the convention in [ElgartHagedorn2012SwitchAdiab, (II.3)] the
residue at the isolated energy is minus the spectral projection. The
regular part takes the value of the reduced inverse at the centre.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The regular part of the source resolvent, extended across the isolated energy e. -/
def regularPart (H : (E →L[ℂ] E)) (e : ℝ) (z : ℂ) : (E →L[ℂ] E) :=
  reduced H e * Ring.inverse (1 - (z - (e : ℂ)) • reduced H e)

namespace Isolated

variable {H : (E →L[ℂ] E)} {e g : ℝ} {z : ℂ}

private theorem disk_unit (h : Isolated H e g) (hz : ‖z - (e : ℂ)‖ ≤ g / 2) :
    IsUnit (1 - (z - (e : ℂ)) • reduced H e) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul]
  refine lt_of_le_of_lt (mul_le_mul hz h.reduced_le (norm_nonneg _) (half_pos h.positive).le) ?_
  rw [← div_eq_mul_inv, div_lt_one h.positive]
  exact half_lt_self h.positive

/-- The regular part is complex differentiable throughout the closed gap disk. -/
theorem regular_on_disk (h : Isolated H e g) :
    DifferentiableOn ℂ (regularPart H e) (closedBall (e : ℂ) (g / 2)) := by
  intro z hz
  have hu := h.disk_unit (mem_closedBall_iff_norm.mp hz)
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - (w - (e : ℂ)) • reduced H e) z := by
    fun_prop
  exact (differentiableAt_const (reduced H e) |>.mul
    ((differentiableAt_inverse (𝕜 := ℂ) hu).comp z hd)).differentiableWithinAt

omit [CompleteSpace E] in
private theorem scaled_shift (H : (E →L[ℂ] E)) (e : ℝ) (z : ℂ) :
    H - z • (1 : (E →L[ℂ] E)) = shifted H e - (z - (e : ℂ)) • (1 : (E →L[ℂ] E)) := by
  rw [shifted, sub_smul, Complex.coe_smul]
  abel

/-- On the gap circle the pole acts on the whole eigenspace from either side. -/
theorem pole_on_proj (h : Isolated H e g) (hz : ‖z - (e : ℂ)‖ = g / 2) :
    sourceResolvent H z * proj H e = -((z - (e : ℂ))⁻¹ • proj H e) ∧
    proj H e * sourceResolvent H z = -((z - (e : ℂ))⁻¹ • proj H e) := by
  obtain ⟨hl, hr, _⟩ := h.circle_resolvent hz
  have hn : z - (e : ℂ) ≠ 0 := norm_pos_iff.mp (hz.symm ▸ half_pos h.positive)
  constructor
  · have hx := congrArg (fun X => X * proj H e) hr
    rw [mul_assoc, scaled_shift H e, sub_mul, h.shift_proj, smul_mul_assoc, one_mul,
      zero_sub, mul_neg, mul_smul_comm] at hx
    nth_rw 2 [← hx]
    rw [smul_neg, inv_smul_smul₀ hn, neg_neg]
  · have hx := congrArg (fun X => proj H e * X) hl
    rw [← mul_assoc, scaled_shift H e, mul_sub, h.proj_shift, mul_smul_comm, mul_one,
      zero_sub, neg_mul, smul_mul_assoc] at hx
    nth_rw 2 [← hx]
    rw [smul_neg, inv_smul_smul₀ hn, neg_neg]

/-- Laurent decomposition on the gap circle for the convention (H − z)⁻¹. -/
theorem pole_decomposition (h : Isolated H e g) (hz : ‖z - (e : ℂ)‖ = g / 2) :
    sourceResolvent H z = regularPart H e z - (z - (e : ℂ))⁻¹ • proj H e := by
  let T := 1 - (z - (e : ℂ)) • reduced H e
  have hu : IsUnit T := h.disk_unit hz.le
  have ht : T = (H - z • (1 : (E →L[ℂ] E))) * reduced H e + proj H e := by
    rw [scaled_shift H e, sub_mul, h.shift_reduced, smul_mul_assoc, one_mul]
    unfold T
    abel
  have hp : proj H e * T = proj H e := by
    unfold T
    rw [mul_sub, mul_one, mul_smul_comm, h.proj_reduced, smul_zero, sub_zero]
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = (sourceResolvent H z + (z - (e : ℂ))⁻¹ • proj H e) * T * Ring.inverse T := by
      rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    _ = regularPart H e z := by
      rw [add_mul, smul_mul_assoc, hp, ht, mul_add, ← mul_assoc,
        (h.circle_resolvent hz).2.1, one_mul, (h.pole_on_proj hz).1, neg_add_cancel_right, ← ht]
      rfl

end Isolated

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
