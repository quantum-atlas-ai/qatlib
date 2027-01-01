/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapSingular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From proximity of a restricted eigenvector to a lower observed norm
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open ContinuousLinearMap
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable {A B X Y : E →L[ℂ] E}


omit [Nontrivial E] in
/-- Move a self-adjoint bounded operator across the complex inner
product, keeping the continuous map visible in the conclusion. -/
theorem move_self (h : IsSelfAdjoint X) (x y : E) :
    ⟪X x,y⟫_ℂ = ⟪x,X y⟫_ℂ := h.isSymmetric x y

omit [Nontrivial E] [CompleteSpace E] in
private theorem observed_norm (x y : E) :
    (⟪x,y⟫_ℂ).re ≤ ‖x‖*‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

omit [Nontrivial E] in
/-- A near-match to the restriction of a short eigenvector forces
a lower bound on the observed norm, even for a degenerate level. -/
theorem observed (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1)
    {c : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1) (he : X v = c • v) :
    c-‖Y v-u‖ ≤ ‖X (Y u)‖ := by
  have hh : (⟪X (Y u),v⟫_ℂ).re = c*(⟪u,Y v⟫_ℂ).re := by
    rw [move_self hx,he,← Complex.coe_smul,inner_smul_right,move_self hy,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hl : 1-(⟪u,Y v⟫_ℂ).re ≤ ‖Y v-u‖ := by
    have h := observed_norm u (u-Y v)
    rw [inner_sub_right,Complex.sub_re,inner_self_eq_norm_sq_to_K,hu,norm_sub_rev] at h
    simpa using h
  have ht := (observed_norm (X (Y u)) v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  rw [hh] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hl h₀,
    mul_le_mul_of_nonneg_right h₁ (norm_nonneg (Y v-u))]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
