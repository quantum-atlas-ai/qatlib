/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Automatic boundedness of all finite Lie graph seminorms on compact time arcs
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

variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


/-- Skew observables on the invariant domain whose real span is
stable under commutation with the generator. No extra continuity
or boundedness assumptions enter this condition. -/
structure Stable (g : Flow D) (H : J → Operator D) : Prop where
  /-- The domain pairing is skew for every basis operator. -/
  skew : ∀ i, Skew (H i)
  /-- Brackets with this generator close on the finite family. -/
  closed : ∀ i, ad g.gen (H i) ∈ hull H

/-- Every member of the real span has a finite pointwise linear
bound in terms of the largest generator norm on the same vector. -/
theorem span_bound {Y : Operator D} (h : Y ∈ hull H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : D, ‖Y v‖ ≤ C * ‖fun i => H i v‖ := by
  induction h using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨i,rfl⟩ := hY
    exact ⟨1,zero_le_one,fun v => by simpa only [one_mul] using
      (norm_le_pi_norm (fun j => H j v) i)⟩
  | zero => exact ⟨0,le_rfl,fun _ => by simp⟩
  | add Y Z _ _ ih jh =>
    obtain ⟨a,ha,h₁⟩ := ih
    obtain ⟨b,hb,h₂⟩ := jh
    refine ⟨a+b,by positivity,fun v => ?_⟩
    rw [LinearMap.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ v) (h₂ v))
  | smul c Y _ ih =>
    obtain ⟨a,ha,h₁⟩ := ih
    refine ⟨‖c‖*a,by positivity,fun v => ?_⟩
    rw [LinearMap.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁ v) (norm_nonneg _)

/-- A common constant controls the variations of all the finitely
many observable norms, independently of the orbit input. -/
theorem Stable.constant (h : Stable g H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : D, ∀ i, ‖ad g.gen (H i) v‖ ≤ K * ‖fun j => H j v‖ := by
  classical
  choose C hc hh using fun i => span_bound (h.closed i)
  refine ⟨∑ j, C j,Finset.sum_nonneg fun i _ => hc i,fun v i => ?_⟩
  refine (hh i v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)

/-- Bounded arcs of every orbit satisfy a local factor-two
estimate with a common positive radius. -/
theorem Stable.doubles (h : Stable g H) (v : D) :
    ∃ r, 0 < r ∧ Doubles (observed H g v) r := by
  obtain ⟨K,hk,he⟩ := h.constant
  apply doubles_of_estimate (fun _ => norm_nonneg _) hk
  intro x y M hm hb
  have hx : 0 ≤ observed H g v x := norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi (s) (hs : s ∈ uIcc x y) : ‖H i (g.act s v)‖ ≤ M :=
    (norm_le_pi_norm (fun j => H j (g.act s v)) i).trans (hb s hs)
  have ha (s) (hs : s ∈ uIcc x y) : ‖ad g.gen (H i) (g.act s v)‖ ≤ K*M :=
    (he _ i).trans (mul_le_mul_of_nonneg_left (hb s hs) hk)
  refine ((h.skew i).norm_variation g v (by positivity) hi ha).trans ?_
  exact add_le_add_left (norm_le_pi_norm (fun j => H j (g.act x v)) i) _

/-- Every compact arc is bounded in all these graph seminorms,
including arcs that might initially lack any known regular time. -/
theorem Stable.bounded (h : Stable g H) (v : D) {K : Set ℝ} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ i, ‖H i (g.act t v)‖ ≤ C := by
  obtain ⟨r,hr,hd⟩ := h.doubles v
  obtain ⟨M,hM⟩ := compact_bound hk fun t _ => all_limited (observed_closed h.skew g v) hr hd t
  refine ⟨max M 0,le_max_right _ _,fun t ht i => ?_⟩
  exact (norm_le_pi_norm (fun j => H j (g.act t v)) i).trans
    ((hM (mem_image_of_mem _ ht)).trans (le_max_left _ _))

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
