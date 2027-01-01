/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Threshold
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Continuous restricted minima of the cubic free energy

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- A minimizing Hamming fraction on the full interval. -/
def Winner (a x : ℝ) : Prop :=
  x ∈ Set.Icc (0:ℝ) 1 ∧ IsMinOn (freeEnergySym 3 a) (Set.Icc (0:ℝ) 1) x

/-- The free energy is continuous even on the two boundary layers. -/
theorem free_cont (a : ℝ) : Continuous (freeEnergySym 3 a) := by
  have he : freeEnergySym 3 a = fun x => gSym 3 x+a*entropyTerm x :=
    funext (freeEnergySym_eq_add 3 a)
  rw [he]
  refine Continuous.add ?_ (continuous_const.mul entropy_continuous)
  unfold gSym
  fun_prop

/-- Every positive-temperature problem has a global minimum. -/
theorem winner_exists (a : ℝ) : ∃ x, Winner a x :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (free_cont a).continuousOn

/-- Minimum value with weights confined to one of the candidate sectors. -/
def bottom (right : Bool) (a : ℝ) :=
  sInf (freeEnergySym 3 a '' sector right)

/-- Compactness supplies a trial realizing each sector value. -/
theorem attained (right : Bool) (a : ℝ) :
    ∃ x ∈ sector right, freeEnergySym 3 a x = bottom right a := by
  have hc : IsCompact (sector right) := by cases right <;> exact isCompact_Icc
  obtain ⟨x,hx,hv⟩ := hc.exists_isMinOn ⟨_,anchor_mem right⟩ (free_cont a).continuousOn
  have hl : IsLeast (freeEnergySym 3 a '' sector right) (freeEnergySym 3 a x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hv hy
  exact ⟨x,hx,hl.csInf_eq.symm⟩

/-- The sector minimum is below the free energy of any point in it. -/
theorem bottom_le {right : Bool} (a : ℝ) (hx : x ∈ sector right) :
    bottom right a ≤ freeEnergySym 3 a x := by
  have hc : IsCompact (sector right) := by cases right <;> exact isCompact_Icc
  exact csInf_le (hc.image (free_cont a)).bddBelow ⟨x,hx,rfl⟩

/-- Uniform perturbation of any trial under a change of temperature. -/
theorem change (a b : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    freeEnergySym 3 a x-freeEnergySym 3 b x ≤ |a-b| * log 2 := by
  rw [freeEnergySym_eq_add,freeEnergySym_eq_add,entropyTerm_eq_neg_binEntropy]
  have hp := mul_le_mul_of_nonneg_right (neg_le_abs (a-b)) (binEntropy_nonneg hx.1 hx.2)
  have hu := mul_le_mul_of_nonneg_left (binEntropy_le_log_two (p := x)) (abs_nonneg (a-b))
  linarith only [hp,hu]

/-- The restricted minimum has the same uniform modulus of continuity
as its individual trials, without choosing a continuous minimizer. -/
theorem bottom_change (right : Bool) (a b : ℝ) :
    bottom right a-bottom right b ≤ |a-b| * log 2 := by
  obtain ⟨x,hx,he⟩ := attained right b
  rw [← he]
  exact (sub_le_sub_right (bottom_le a hx) _).trans (change a b (sector_sub _ hx))

/-- Continuity of the minimum in temperature, including at crossings. -/
theorem bottom_cont (right : Bool) : Continuous (bottom right) := by
  rw [continuous_iff_continuousAt]
  intro a
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hh := ((continuous_id'.continuousAt (x := a)).tendsto.sub_const a).abs.mul_const (log 2)
  rw [sub_self,abs_zero,zero_mul] at hh
  refine squeeze_zero (fun b => dist_nonneg) ?_ hh
  intro b
  rw [Real.dist_eq,abs_le]
  have he := bottom_change right a b
  rw [abs_sub_comm] at he
  exact ⟨by linarith only [he],bottom_change right b a⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
