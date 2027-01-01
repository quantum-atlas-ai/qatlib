/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.MissedPulse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the uniformly distributed search at the packed rate

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- A unit-normalized row amplitude for one mark in every clique. -/
theorem last_unit (m : ℕ) : lastCoupling m 1 = ρ m := by simp [lastCoupling]

/-- At a dimensionless rate at least two the marked component can
be canceled with a correction of size at most ρ. -/
theorem high_weight (hb : 2 ≤ β) :
    0 < markedWeight β ∧ markedWeight β ≤ 1 ∧ markedWeight β * β ≤ 2 := by
  have hs : 1 ≤ β-1 := by linarith
  have ha : markedWeight β ≤ 1 := inv_le_one_of_one_le₀ hs
  exact ⟨inv_pos.mpr (by linarith),ha,by linarith [weight_cancel (by linarith : 1 < β)]⟩

/-- With one mark per clique the effective marked component is small
at high rates. -/
theorem distributed_defect (h : Layout Finset.univ F 1) (hm : 0 < m)
    (hb : 2 ≤ β) (he : (m:ℝ)*γ = β) :
    shifted F γ (start m + ((markedWeight β * ρ m:ℝ):ℂ) • uniform F) =
      ((markedWeight β * β:ℝ):ℂ) • ((ρ m:ℂ)^2 •
        ((ρ m:ℂ) • (uniform F - uniform (reverseSet F)) - start m)) := by
  have hp := h.projection (by decide)
  have ht := h.last_marks hm γ
  rw [all_rows,last_unit] at hp
  rw [all_rows,last_unit,he] at ht
  have hs : shifted F γ (uniform F) =
      (γ:ℂ) • (uniform F - uniform (reverseSet F)) +
      ((β-1:ℝ):ℂ) • (uniform F - (ρ m:ℂ) • start m) - (ρ m:ℂ) • start m :=
    eq_sub_of_add_eq ht
  have ha := weight_cancel (by linarith : 1 < β)
  have hx : (markedWeight β:ℂ) * (β:ℂ) = 1 + markedWeight β := by
    exact_mod_cast (show markedWeight β * β = 1 + markedWeight β by linarith)
  rw [map_add,start_shift,hp,map_smul,hs,rate_eq hm he]
  push_cast
  linear_combination (norm := module) (ρ m:ℂ) • (congrArg (fun z : ℂ => z • uniform F) hx)

/-- The same single-stage clock leaves the state in its initial ray when
the dimensionless rate is at least two. -/
theorem distributed_wrong (h : Layout Finset.univ F 1) (hm : 0 < m)
    (hb : 2 ≤ (m:ℝ)*γ) : stay F γ ≤ (4+3*Real.pi)*ρ m := by
  have hp : 0 < (Finset.univ : Finset (Label m)).card := by simp [Label]
  obtain ⟨hf,hf'⟩ := h.mark_norms (by decide) hp
  obtain ⟨hw,hw',ha⟩ := high_weight hb
  have hr := rho_pos hm
  have hβ : 0 < (m:ℝ)*γ := by linarith
  apply stay_bound hm (x := start m + ((markedWeight (m*γ)*ρ m:ℝ):ℂ) • uniform F)
  · rw [norm_sub_rev,add_sub_cancel_left,real_norm,hf,mul_one,abs_of_pos (by positivity)]
    nlinarith
  rw [distributed_defect h hm hb rfl,real_norm,rho2_norm,abs_of_pos (by positivity)]
  have he : ρ m * ‖uniform F - uniform (reverseSet F)‖ ≤ 2 :=
    (mul_le_of_le_one_left (norm_nonneg _) (rho_le hm)).trans
      ((norm_sub_le _ _).trans (by rw [hf,hf']; norm_num))
  refine (mul_le_mul ha (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _))
    (by positivity) (by norm_num)).trans ?_
  rw [rho_norm hm,start_norm hm]
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (ρ m))]

end Qatlib.Papers.WongMultimark16.Search.Physical
