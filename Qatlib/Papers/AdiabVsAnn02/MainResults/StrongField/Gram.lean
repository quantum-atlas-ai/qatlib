/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Schur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform quadratic bound for both root-excited coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Three-coordinate quadratic form before taking a Schur complement. -/
def gram (U V W : ℝ) :=
  F.L*U^2+F.R*V^2+(F.L+F.R+F.f)*W^2+4*F.k*U*V+2*F.b*U*W+2*F.e*V*W

/-- Exact elimination of the ordinary-bit coordinate. -/
theorem gram_eq (U V W : ℝ) :
    F.gram U V W = F.L*(U+F.r*F.H*F.h*V+F.shift*W)^2 +
      (1-s)*(F.A*V^2+2*F.B*V*W+F.C*W^2) := by
  unfold gram b
  linarith only [congrArg (· * V^2) F.schur_A,congrArg (· * W^2) F.schur_C,
    congrArg (· * V * W) F.schur_B,congrArg (· * U * V) F.k_eq,
    congrArg (· * F.shift * V * W) F.k_eq]

private theorem block (V W : ℝ) :
    (d^2-1)*(V^2+W^2) ≤ (4*d+1)*(F.A*V^2+2*F.B*V*W+F.C*W^2) := by
  have h₀ := mul_nonneg F.Δ_pos.le (show 0 ≤ V^2+W^2 by positivity)
  have h₁ : F.Δ*(V^2+W^2) ≤ (F.A+F.C)*(F.A*V^2+2*F.B*V*W+F.C*W^2) := by
    rw [← F.det]
    linarith only [sq_nonneg (F.A*V+F.B*W),sq_nonneg (F.B*V+F.C*W)]
  have h₂ := nonneg_of_mul_nonneg_right (h₀.trans h₁) (add_pos F.A_pos F.C_pos)
  have h₃ : F.A+F.C ≤ 4*d+1 := by linarith only [F.trace_eq,F.S_le,F.r_le]
  exact (mul_le_mul_of_nonneg_right F.margin (by positivity)).trans
    (h₁.trans (mul_le_mul_of_nonneg_right h₃ h₂))

/-- The diagonal needed for the split weights has a uniform lower bound. -/
theorem pivot : d^2-1 ≤ (4*d+1)*F.A := by
  simpa using F.block 1 0

/-- Uniform coercivity in the two directions with excited root. The
vanishing factor 1−s is kept explicit at the terminal end. -/
theorem coercive (U V W : ℝ) :
    (d^2-1)*(1-s)*(V^2+W^2) ≤ (4*d+1)*F.gram U V W := by
  rw [F.gram_eq]
  have hd := zero_lt_one.trans F.strong
  have hh := F.L_pos
  have h₁ := mul_le_mul_of_nonneg_left (F.block V W) F.c_pos.le
  linarith only [h₁,show 0 ≤ (4*d+1)*F.L*(U+F.r*F.H*F.h*V+F.shift*W)^2 by positivity]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
