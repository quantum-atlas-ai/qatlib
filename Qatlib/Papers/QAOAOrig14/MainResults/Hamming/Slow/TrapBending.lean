/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapSecondDerivative
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapSingular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Curvature control of the off-diagonal adiabatic coupling
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable (D : Data E) {s : ℝ}


omit [Nontrivial E] in
/-- The ground projection is positive. -/
theorem projection_positive (s : ℝ) : 0 ≤ D.P s := by
  unfold Data.P proj
  apply cfc_nonneg
  intro x _
  split <;> norm_num

/-- The reduced resolvent is positive because the selected
energy is the bottom of the spectrum. -/
theorem reduced_positive (s : ℝ) : 0 ≤ D.R s := by
  unfold Data.R reduced
  apply cfc_nonneg
  intro x hx
  exact inv_nonneg.mpr (sub_nonneg.mpr ((ground_isLeast (D.self _)).2 hx))

private theorem polarized (hs : s ∈ Ioo (0:ℝ) 1) :
    star (D.B*D.P s)*D.R s*(D.B*D.P s) = bending D s • D.P s := by
  have h : IsSelfAdjoint (D.P s) := IsSelfAdjoint.cfc
  rw [star_mul,h.star_eq,(velocity_self D).star_eq,← mul_assoc,bending_eq D hs]

/-- Energy concavity follows from the exact compressed identity. -/
theorem bending_nonneg (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ bending D s := by
  have h := star_left_conjugate_nonneg (reduced_positive D s) (D.B*D.P s)
  rw [polarized D hs] at h
  by_contra! he
  have h₁ := smul_nonneg (neg_nonneg.mpr he.le) (projection_positive D s)
  rw [neg_smul,neg_nonneg] at h₁
  have h₂ := congrArg norm (le_antisymm h₁ h)
  have hp : ‖D.P s‖ = 1 := (D.isolated _ ⟨hs.1.le,hs.2.le⟩).proj_norm
  rw [norm_smul,hp,mul_one,norm_zero,Real.norm_eq_abs,abs_eq_zero] at h₂
  exact he.ne h₂

omit [Nontrivial E] in
private theorem square_bound (A Y : E →L[ℂ] E) (ha : 0 ≤ A) (hn : ‖A‖ ≤ 1) :
    ‖A*Y‖^2 ≤ ‖star Y*A*Y‖ := by
  have h := star_left_conjugate_le_conjugate
    (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha hn) Y
  have hx := (ContinuousLinearMap.nonneg_iff_isPositive.mp ha).isSelfAdjoint
  have he : star Y*(A*A)*Y = star (A*Y)*(A*Y) := by
    rw [star_mul,hx.star_eq]
    simp only [mul_assoc]
  rw [he] at h
  rw [sq,← CStarRing.norm_star_mul_self]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg h (star_mul_self_nonneg _)

/-- The square of the off-diagonal ground coupling is paid for by
the energy curvature, with one power of the actual uniform gap. -/
theorem speed_square (hs : s ∈ Ioo (0:ℝ) 1) :
    D.g*‖D.R s*D.B*D.P s‖^2 ≤ bending D s := by
  have hi := D.isolated s ⟨hs.1.le,hs.2.le⟩
  have hg := D.positive
  have hn : ‖D.g • D.R s‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hg]
    exact (mul_le_mul_of_nonneg_left hi.reduced_le hg.le).trans_eq (mul_inv_cancel₀ hg.ne')
  have ha := smul_nonneg hg.le (reduced_positive D s)
  have hp : ‖D.P s‖ = 1 := hi.proj_norm
  have h := square_bound _ (D.B*D.P s) ha hn
  rw [smul_mul_assoc,← mul_assoc (D.R s),mul_smul_comm,smul_mul_assoc,
    polarized D hs,norm_smul,norm_smul,norm_smul,hp,mul_one,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (bending_nonneg D hs),abs_of_pos hg] at h
  apply le_of_mul_le_mul_left _ hg
  linarith only [h]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
