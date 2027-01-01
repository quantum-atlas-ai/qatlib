/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GapSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complete graphs have a single basin and a single peak set for every landscape

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Complete

omit [Fintype V] [DecidableEq V] in
/-- On the complete graph every induced vertex set is preconnected. -/
theorem sets (S : Set V) : ((⊤ : SimpleGraph V).induce S).Preconnected := by
  intro x y
  by_cases h : x.val = y.val
  · have he := Subtype.ext h
    subst y
    exact ⟨.nil⟩
  have he : ((⊤ : SimpleGraph V).induce S).Adj x y := (SimpleGraph.top_adj _ _).mpr h
  exact he.reachable

omit [Fintype V] in
/-- This applies in particular to the set of all weak peaks, also for a basis vector. -/
theorem peaked (u : V → ℝ) : IsSinglePeaked ⊤ u := sets _

omit [Fintype V] in
/-- Every potential on the complete graph satisfies the single-basin condition. -/
theorem basin (W : V → ℝ) : IsSingleBasin ⊤ W := fun _ => sets _

/-- At every positive kinetic coefficient, the ground state is positive and single-peaked. -/
theorem physical [Nonempty V] (W : V → ℝ) (hs : s < 1) :
    PeakedAt ⊤ W s := by
  have hc : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  exact ⟨_,_,state_pos hc _,path_ground ⊤ W hs,peaked _⟩

/-- Degree of a complete-graph vertex in real units. -/
theorem degree (i : V) : ((⊤ : SimpleGraph V).degree i:ℝ) = (Fintype.card V:ℝ)-1 := by
  let _ : Nonempty V := ⟨i⟩
  have h : (⊤ : SimpleGraph V).degree i = Fintype.card V - 1 :=
    SimpleGraph.complete_graph_degree i
  rw [h,Nat.cast_sub Fintype.card_pos,Nat.cast_one]

/-- The kinetic action is N times the coordinate minus the sum of all coordinates. -/
theorem row (u : V → ℝ) (i : V) :
    ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u) i =
      Fintype.card V*u i-∑ j, u j := by
  have he := Finset.sum_add_sum_compl ({i} : Finset V) u
  rw [Finset.sum_singleton] at he
  rw [SimpleGraph.lapMatrix_mulVec_apply,degree,SimpleGraph.neighborFinset_top]
  linarith only [he]

/-- Real quadratic form of the complete graph Laplacian. -/
theorem form (u : V → ℝ) :
    qform ((⊤ : SimpleGraph V).lapMatrix ℝ) u =
      Fintype.card V*(u ⬝ᵥ u)-(∑ j, u j)^2 := by
  rw [qform,dotProduct,dotProduct,Finset.mul_sum,sq,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row]
  ring

variable [Nontrivial V]

/-- On the orthogonal complement of the uniform state the driver is exactly N. -/
theorem second_early (hn : ∀ i, 0 ≤ W i) (hs : 0 ≤ s) :
    (1-s)*Fintype.card V ≤ second (path_real ⊤ W s) := by
  obtain ⟨u,hu,hp,he⟩ := plane_trial (path_real ⊤ W s) 1
  have hz : ∑ i, u i = 0 := by simpa [dotProduct] using hu
  rw [path_form,form,hz,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at he
  have hm : 0 ≤ ∑ i, W i*u i^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hn _) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hs hm)) he

/-- Comparing with the minimum site gives a pointwise gap of at least 1−s. -/
theorem early (hn : ∀ i, 0 ≤ W i) (hx : W x = 0) (hs : 0 ≤ s) :
    1-s ≤ pathGap ⊤ W s := by
  have hh := path_trial ⊤ W s x
  rw [degree,hx] at hh
  unfold pathGap
  linarith only [hh,second_early hn hs]

end Complete

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
