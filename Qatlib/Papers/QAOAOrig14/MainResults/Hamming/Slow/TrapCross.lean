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
# Crossed positive and negative spectral parts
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
private theorem mixed_form (hx : 0 ≤ X) {u v : E}
    (h₁ : (X*Y) v = (‖X*Y‖:ℂ) • u) (h₂ : star (X*Y) u = (‖X*Y‖:ℂ) • v)
    (he : X*A*Y = X*(X*Y)+(X*Y)*Y) :
    (⟪A (Y v), X u⟫_ℂ).re =
      ‖X*Y‖*((⟪X u,u⟫_ℂ).re+(⟪Y v,v⟫_ℂ).re) := by
  have hf := (ContinuousLinearMap.nonneg_iff_isPositive.mp hx).inner_left_eq_inner_right
    (A (Y v)) u
  have hh : X (A (Y v)) = X ((X*Y) v) + (X*Y) (Y v) := DFunLike.congr_fun he v
  rw [← hf,hh,h₁,map_smul,inner_add_left,← adjoint_inner_right,← star_eq_adjoint,h₂,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.add_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- A dimension-independent estimate for the product of the positive
and negative parts of two different bounded Hamiltonians. The identity
is a Sylvester equation tested on a top singular vector pair. -/
theorem cross_bound [FiniteDimensional ℂ E] (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hx' : ‖X‖ ≤ 1) (hy' : ‖Y‖ ≤ 1) (he : X*A*Y = X*(X*Y)+(X*Y)*Y) :
    ‖X*Y‖ ≤ ‖A‖/2 := by
  by_cases hz : X*Y = 0
  · rw [hz,norm_zero]
    positivity
  obtain ⟨u,v,hv,h₁,h₂⟩ := norm_pair hz
  have hv' : Y v ≠ 0 := by
    intro h
    have h₀ : (X*Y) v = 0 := (congrArg X h).trans (map_zero X)
    have h₃ : (‖X*Y‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hu := (smul_eq_zero.mp (h₁.symm.trans h₀)).resolve_left h₃
    rw [hu,map_zero] at h₂
    exact hv ((smul_eq_zero.mp h₂.symm).resolve_left h₃)
  let b := (⟪X u,u⟫_ℂ).re+(⟪Y v,v⟫_ℂ).re
  have hl : ‖X u‖^2+‖Y v‖^2 ≤ b :=
    add_le_add (square_contraction hx hx' u) (square_contraction hy hy' v)
  have hb : 0 < b := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv'))) hl
  have h : ‖X*Y‖*b ≤ ‖A‖*‖Y v‖*‖X u‖ := by
    unfold b
    rw [← mixed_form hx h₁ h₂ he]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)))
  apply le_of_mul_le_mul_right _ hb
  linarith only [h,mul_le_mul_of_nonneg_left hl (norm_nonneg A),
    mul_nonneg (norm_nonneg A) (sq_nonneg (‖X u‖-‖Y v‖))]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
