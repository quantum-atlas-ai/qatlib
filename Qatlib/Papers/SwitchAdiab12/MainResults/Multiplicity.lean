/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralBranch
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-!
# Multiplicity along a continuously selected branch

The second remark after Assumption I.1 in [ElgartHagedorn2012SwitchAdiab]
concerns finite initial rank. Nearby idempotents at distance less than one
give injections of their ranges in both directions. This proves constancy
of the algebraic rank, hence in particular the stated finite-rank result.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

omit [CompleteSpace E] in
private theorem rank_bound {P Q : (E →L[ℂ] E)} (hp : P * P = P) (hd : ‖P - Q‖ < 1) :
    Module.rank ℂ (LinearMap.range P.toLinearMap) ≤
    Module.rank ℂ (LinearMap.range Q.toLinearMap) := by
  let T := Q.toLinearMap.rangeRestrict.comp (LinearMap.range P.toLinearMap).subtype
  refine T.rank_le_of_injective ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ h₀
  have hpx : P x = x := by
    obtain ⟨v, rfl⟩ := hx
    exact DFunLike.congr_fun hp v
  have hqx : Q x = 0 := congrArg Subtype.val h₀
  have hn := (P - Q).le_opNorm x
  rw [sub_apply, hpx, hqx, sub_zero] at hn
  apply Subtype.ext
  change x = 0
  by_contra h
  exact hn.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) hd)

/-- The algebraic rank of the full eigenspace is constant along a continuous
isolated branch. This includes every finite multiplicity. -/
theorem rank_constant (s t : ℝ) :
    Module.rank ℂ (LinearMap.range (A.P s).toLinearMap) =
    Module.rank ℂ (LinearMap.range (A.P t).toLinearMap) := by
  have h : IsLocallyConstant (fun u => Module.rank ℂ (LinearMap.range (A.P u).toLinearMap)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have hp := tendsto_iff_norm_sub_tendsto_zero.mp (A.continuous_P.tendsto x)
    filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with y hy
    have hd : ‖A.P y - A.P x‖ < 1 := hy
    have hr : ‖A.P x - A.P y‖ < 1 := by rwa [norm_sub_rev]
    exact le_antisymm (rank_bound (A.isolated y).idempotent hd)
      (rank_bound (A.isolated x).idempotent hr)
  exact h.apply_eq_of_preconnectedSpace s t

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
