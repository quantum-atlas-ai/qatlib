/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Weights
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Odd
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Detecting an optimal string by a product of local tests

The total loss on any subset of edges is at most one on an
optimal assignment. Hence the product of the half-credit
tests on that subset is at least one half.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Graph Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V I : Type}

private theorem prod_loss (s : Finset I) (f : I → ℝ) (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : ∏ j ∈ s, f j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (h j).1) (fun j _ => (h j).2)
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (h i).2) (sub_nonneg.mpr hp)]

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] [Fintype I] {u v : I → V}

omit [Fintype V] [Fintype G.edgeSet] [Fintype I] in
/-- Mutually disjoint one-layer supports imply distinct unordered edges. -/
theorem distinct_roots
    (hs : ∀ i j, i ≠ j → Disjoint (sitesAt G 1 (u i) (v i)) (sitesAt G 1 (u j) (v j))) :
    Function.Injective (fun i => s(u i,v i)) := by
  intro i j he
  by_contra hn
  have hi : u i ∈ sitesAt G 1 (u i) (v i) := Finset.mem_union_left _ (root_mem _ _ _ _)
  apply Finset.disjoint_left.mp (hs i j hn) hi
  rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩
  · exact Finset.mem_union_left _ (h.symm ▸ root_mem _ _ _ _)
  · exact Finset.mem_union_right _ (h.symm ▸ root_mem _ _ _ _)

/-- Any collection of distinct ring edges passes the product
threshold on every optimal string, for either ring parity. -/
theorem optimal_test (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (ha : ∀ i, G.Adj (u i) (v i))
    (hs : ∀ i j, i ≠ j → Disjoint (sitesAt G 1 (u i) (v i)) (sitesAt G 1 (u j) (v j)))
    (x : V → Bool) (hx : cut G.edgeFinset x = best (instanceOf G)) :
    1 ≤ 2 * ∏ i, weight s(u i,v i) x := by
  let e := fun i => s(u i,v i)
  have hm : Finset.univ.image e ⊆ G.edgeFinset := by
    intro a he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (ha i)
  have hsum : ∑ i, (1-score (e i) x) ≤ 1 := by
    have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => 1-score a x)
      hm (fun a _ _ => sub_nonneg.mpr (score_range a x).2)
    rw [Finset.sum_image (show Function.Injective e from distinct_roots hs).injOn] at hu
    refine hu.trans ?_
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,edge_number hd]
    change (Fintype.card V:ℝ) - cut G.edgeFinset x ≤ 1
    rw [hx,best_eq hd hc]
    split <;> linarith
  have ht := prod_loss Finset.univ (fun i => weight (e i) x) (fun i => weight_range _ _)
  have he : ∑ i, (1-score (e i) x) = 2 * ∑ i, (1-weight (e i) x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold weight; ring
  change 1 ≤ 2 * ∏ i, weight (e i) x
  linarith only [hsum,ht,he]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
