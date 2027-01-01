/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.WeakPair
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A commutator estimate for graph norms on arbitrary bounded arcs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The scalar mean value estimate on an interval in either
orientation, including derivatives only relative to the interval. -/
theorem scalar_arc {f f' : ℝ → ℂ} {x y C : ℝ}
    (hd : ∀ t ∈ uIcc x y, HasDerivWithinAt f (f' t) (uIcc x y) t)
    (hb : ∀ t ∈ uIcc x y, ‖f' t‖ ≤ C) :
    ‖f y - f x‖ ≤ C * dist x y := by
  rcases le_total x y with h|h
  · rw [uIcc_of_le h] at hd hb
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun t ht => hb t (Ico_subset_Icc_self ht)) y (right_mem_Icc.mpr h)
  · rw [uIcc_comm,uIcc_of_le h] at hd hb
    rw [norm_sub_rev,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun t ht => hb t (Ico_subset_Icc_self ht)) x (right_mem_Icc.mpr h)

/-- A uniform scalar derivative bound for every fixed test vector
gives the full norm estimate on the original, possibly incomplete domain. -/
theorem weak_arc {z : ℝ → D} {x y C : ℝ} (hc : 0 ≤ C)
    (h : ∀ w : D, ∃ f' : ℝ → ℂ,
      (∀ t ∈ uIcc x y, HasDerivWithinAt (fun s => ⟪w, z s⟫) (f' t) (uIcc x y) t) ∧
      ∀ t ∈ uIcc x y, ‖f' t‖ ≤ ‖w‖ * C) :
    ‖z y - z x‖ ≤ C * dist x y := by
  apply (weak_iff _ (by positivity)).mpr
  intro w
  obtain ⟨f',hd,hb⟩ := h w
  rw [inner_sub_right,← mul_assoc]
  exact scalar_arc hd hb

/-- Moving both test and input by the same isometry is equivalent
to observing the inverse-transported vector at a fixed test. -/
theorem inner_transfer (g : Flow D) (t : ℝ) (w v : D) :
    ⟪w, g.act (-t) v⟫ = ⟪g.act t w, v⟫ := by
  rw [← (g.act t).inner_map_map w,← g.add,add_neg_cancel,g.zero]

/-- On every bounded arc the variation of a single observable's
norm is controlled by its commutator alone. -/
theorem Skew.norm_variation {Y : Operator D} (hy : Skew Y) (g : Flow D) (v : D)
    {x y C M : ℝ} (hc : 0 ≤ C) (hm : ∀ s ∈ uIcc x y, ‖Y (g.act s v)‖ ≤ M)
    (hb : ∀ s ∈ uIcc x y, ‖ad g.gen Y (g.act s v)‖ ≤ C) :
    ‖Y (g.act y v)‖ ≤ ‖Y (g.act x v)‖ + C * dist x y := by
  let z := fun s => g.act (-s) (Y (g.act s v))
  have hh : ‖z y - z x‖ ≤ C * dist x y := by
    apply weak_arc hc
    intro w
    refine ⟨fun t => -⟪g.act t w, ad g.gen Y (g.act t v)⟫,?_,?_⟩
    · intro t _
      simp only [z,inner_transfer]
      exact hy.pair_derivative g w v t hm
    · intro t ht
      rw [norm_neg]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
  have hz : ‖z y‖ ≤ ‖z x‖ + C * dist x y := by
    linarith only [norm_sub_norm_le (z y) (z x),hh]
  simpa only [z,LinearIsometryEquiv.norm_map] using hz

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
