/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.Sharpness.Revealment
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DecisionTrees.SensitivityCertificateTree
import Mathlib.Tactic

/-! # Expected reads, maximum influence and optimal depth

Pruning queries fixed by a path converts an arbitrary Public decision tree to one
which reads each coordinate at most once without increasing depth. This permits using
the weighted inequality for the minimum over all exact trees.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness.Revealment
open Qatlib.Papers.Influence26 (Cube uniformMean)
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DecisionTrees
open scoped BigOperators
noncomputable section
variable {n : ℕ}

private theorem path_in_labels (x : Cube n) (t : BoolQueryTree (Fin n) Bool) : path x t ⊆ labels t := by
  induction t with
  | halt c => simp [path,labels]
  | ask i a b ia ib =>
    cases e : x i <;> simp only [path,labels,e,Bool.false_eq_true,↓reduceIte]
    · exact Finset.insert_subset_insert i (ia.trans Finset.subset_union_left)
    · exact Finset.insert_subset_insert i (ib.trans Finset.subset_union_right)

/-- Each queried coordinate contributes once to the execution length of a read-once tree. -/
theorem path_card_eq_reads (t : BoolQueryTree (Fin n) Bool) (h : ReadOnce t) (x : Cube n) :
    (path x t).card=(BoolQueryTree.Run x t).2 := by
  induction t with
  | halt c => rfl
  | ask i a b ia ib =>
    obtain ⟨aFree,bFree,ha,hb⟩ := h
    have ea : i ∉ path x a := fun mem => aFree (path_in_labels x a mem)
    have eb : i ∉ path x b := fun mem => bFree (path_in_labels x b mem)
    cases z : x i <;> simp [z,path,BoolQueryTree.Run,ea,eb,ia ha,ib hb]

/-- The total revealment is the expected number of queries of a read-once tree. -/
theorem sum_probability_eq_mean_reads (t : BoolQueryTree (Fin n) Bool) (ht : ReadOnce t) :
    (∑ j, probability t j) = uniformMean (fun x : Cube n => ((BoolQueryTree.Run x t).2:ℝ)) := by
  classical
  unfold probability uniformMean
  rw [← Finset.sum_div,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  change (∑ i, if i ∈ path x t then (1:ℝ) else 0) = ((BoolQueryTree.Run x t).2:ℝ)
  rw [← path_card_eq_reads t ht x, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem mean_reads_le_depth (t : BoolQueryTree (Fin n) Bool) :
    uniformMean (fun x : Cube n => ((BoolQueryTree.Run x t).2:ℝ)) ≤ t.MaxQueries := by
  have one (x : Cube n) : ((BoolQueryTree.Run x t).2:ℝ) ≤ t.MaxQueries := by
    exact_mod_cast BoolQueryTree.run_queries_le x t
  have count : (Fintype.card (Cube n):ℝ) ≠ 0 := by positivity
  unfold uniformMean
  calc
    _ ≤ (∑ _x : Cube n, (t.MaxQueries:ℝ)) / Fintype.card (Cube n) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => one x)) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ count

/-- A read-once exact tree has a coordinate whose flip influence times its expected
query count is at least four times the Boolean variance. -/
theorem expected_reads_times_influence [Nonempty (Fin n)]
    (g : Cube n → Bool) (t : BoolQueryTree (Fin n) Bool) (ht : ReadOnce t)
    (correct : ∀ x, (BoolQueryTree.Run x t).1=g x) :
    ∃ j, 4*outputMass g true*outputMass g false ≤
      uniformMean (fun x : Cube n => ((BoolQueryTree.Run x t).2:ℝ)) * InfluenceBound.infl g j := by
  classical
  obtain ⟨i,_,maxeq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (InfluenceBound.infl g)
  refine ⟨i,(decision_tree_influence_inequality t g ht correct).trans ?_⟩
  rw [← sum_probability_eq_mean_reads t ht, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have p0 : 0 ≤ probability t j := by
    unfold probability uniformMean
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num)) (by positivity)
  have q : InfluenceBound.infl g j ≤ InfluenceBound.infl g i := by
    rw [← maxeq]
    exact Finset.le_sup' _ (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_left q p0

private theorem prune_known (t : BoolQueryTree (Fin n) Bool) (K : Finset (Fin n)) (a : Cube n) :
    ∃ u : BoolQueryTree (Fin n) Bool, ReadOnce u ∧ (∀ i ∈ K, i ∉ labels u) ∧ u.MaxQueries ≤ t.MaxQueries ∧
      ∀ x : Cube n, (∀ i ∈ K, x i = a i) → (BoolQueryTree.Run x u).1 = (BoolQueryTree.Run x t).1 ∧
        (BoolQueryTree.Run x u).2 ≤ (BoolQueryTree.Run x t).2 := by
  classical
  induction t generalizing K a with
  | halt b => exact ⟨.halt b,trivial,by simp [labels],le_rfl,fun _ _ => ⟨rfl,le_rfl⟩⟩
  | ask i lo hi il ih =>
    by_cases known : i ∈ K
    · cases bv : a i with
      | false =>
        obtain ⟨u,hr,hk,hd,he⟩ := il K a
        refine ⟨u,hr,hk,(by simp only [BoolQueryTree.MaxQueries]; omega),?_⟩
        intro x hx
        have hbit := (hx i known).trans bv
        obtain ⟨value,cost⟩ := he x hx
        simpa [BoolQueryTree.Run,hbit] using
          And.intro value (cost.trans (Nat.le_succ (BoolQueryTree.Run x lo).2))
      | true =>
        obtain ⟨u,hr,hk,hd,he⟩ := ih K a
        refine ⟨u,hr,hk,(by simp only [BoolQueryTree.MaxQueries]; omega),?_⟩
        intro x hx
        have hbit := (hx i known).trans bv
        obtain ⟨value,cost⟩ := he x hx
        simpa [BoolQueryTree.Run,hbit] using
          And.intro value (cost.trans (Nat.le_succ (BoolQueryTree.Run x hi).2))
    · obtain ⟨l,hl,fl,dl,el⟩ := il (insert i K) (Function.update a i false)
      obtain ⟨r,hr,fr,dr,er⟩ := ih (insert i K) (Function.update a i true)
      refine ⟨.ask i l r, ⟨fl i (by simp),fr i (by simp),hl,hr⟩,?_,?_,?_⟩
      · intro j hj
        have ne : j ≠ i := fun eq => known (eq ▸ hj)
        simp [labels,ne,fl j (Finset.mem_insert_of_mem hj),fr j (Finset.mem_insert_of_mem hj)]
      · simp only [BoolQueryTree.MaxQueries]; omega
      · intro x hx
        have extra (b : Bool) (bit : x i=b) :
            ∀ j ∈ insert i K, x j=(Function.update a i b) j := by
          intro j m
          rcases Finset.mem_insert.mp m with rfl | hj
          · simpa using bit
          · have ne : j ≠ i := fun eq => known (eq ▸ hj)
            simpa [ne] using hx j hj
        cases bv : x i with
        | false =>
          obtain ⟨value,cost⟩ := el x (extra false bv)
          simpa [BoolQueryTree.Run,bv] using And.intro value (Nat.add_le_add_right cost 1)
        | true =>
          obtain ⟨value,cost⟩ := er x (extra true bv)
          simpa [BoolQueryTree.Run,bv] using And.intro value (Nat.add_le_add_right cost 1)

/-- Pruning queries whose answers are fixed by the path preserves the Boolean output
and weakly decreases the execution length separately on every input. -/
theorem read_once_pruning_preserves_runs (t : BoolQueryTree (Fin n) Bool) :
    ∃ u : BoolQueryTree (Fin n) Bool, ReadOnce u ∧ u.MaxQueries ≤ t.MaxQueries ∧
      ∀ x, (BoolQueryTree.Run x u).1 = (BoolQueryTree.Run x t).1 ∧
        (BoolQueryTree.Run x u).2 ≤ (BoolQueryTree.Run x t).2 := by
  classical
  obtain ⟨u,hr,_,hd,he⟩ := prune_known t ∅ (fun _ => false)
  exact ⟨u,hr,hd,fun x => he x (by simp)⟩

/-- Any exact deterministic tree, including one making redundant repeated queries, has
a coordinate whose flip influence times its actual mean query count is at least four
times the Boolean variance. -/
theorem arbitrary_tree_expected_reads_times_influence [Nonempty (Fin n)]
    (g : Cube n → Bool) (t : BoolQueryTree (Fin n) Bool)
    (correct : ∀ x, (BoolQueryTree.Run x t).1=g x) :
    ∃ j, 4*outputMass g true*outputMass g false ≤
      uniformMean (fun x : Cube n => ((BoolQueryTree.Run x t).2:ℝ)) * InfluenceBound.infl g j := by
  classical
  obtain ⟨u,hr,_,h⟩ := read_once_pruning_preserves_runs t
  obtain ⟨j,lower⟩ := expected_reads_times_influence g u hr (fun x => (h x).1.trans (correct x))
  have point (x : Cube n) : ((BoolQueryTree.Run x u).2:ℝ) ≤ (BoolQueryTree.Run x t).2 := by
    exact_mod_cast (h x).2
  have avg : uniformMean (fun x : Cube n => ((BoolQueryTree.Run x u).2:ℝ)) ≤
      uniformMean (fun x : Cube n => ((BoolQueryTree.Run x t).2:ℝ)) := by
    unfold uniformMean
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => point x)) (by positivity)
  refine ⟨j,lower.trans (mul_le_mul_of_nonneg_right avg ?_)⟩
  unfold InfluenceBound.infl
  positivity

/-- An exact decision tree attaining the Public infimum can be pruned to be read-once
without losing its depth guarantee. -/
theorem read_once_optimal_tree (g : Cube n → Bool) :
    ∃ t : BoolQueryTree (Fin n) Bool, ReadOnce t ∧ t.MaxQueries ≤ deterministicQueryComplexity g ∧
      ∀ x, (BoolQueryTree.Run x t).1 = g x := by
  classical
  let T := {t : BoolQueryTree (Fin n) Bool // ∀ x, (BoolQueryTree.Run x t).1=g x}
  obtain ⟨t,ht,_⟩ := certificateTree_exists g
  have pos : (Set.range (fun u : T => u.val.MaxQueries)).Nonempty :=
    ⟨_,⟨⟨t,ht⟩,rfl⟩⟩
  obtain ⟨u,hu⟩ := Nat.sInf_mem pos
  obtain ⟨v,hv,_,hdepth,he⟩ := prune_known u.val ∅ (fun _ => false)
  refine ⟨v,hv,hdepth.trans_eq hu,?_⟩
  intro x
  exact (he x (by simp)).1.trans (u.property x)

/-- Four times the Boolean variance is bounded by optimal worst-case depth times a single
coordinate's flip influence. This product form also handles constant functions. -/
theorem optimal_depth_times_influence [Nonempty (Fin n)] (g : Cube n → Bool) :
    ∃ j, 4*outputMass g true*outputMass g false ≤
      (deterministicQueryComplexity g:ℝ) * InfluenceBound.infl g j := by
  obtain ⟨t,ht,depth,corr⟩ := read_once_optimal_tree g
  obtain ⟨j,h⟩ := expected_reads_times_influence g t ht corr
  have di : (t.MaxQueries:ℝ) ≤ deterministicQueryComplexity g := by exact_mod_cast depth
  refine ⟨j,h.trans (mul_le_mul_of_nonneg_right ((mean_reads_le_depth t).trans di) ?_)⟩
  unfold InfluenceBound.infl
  positivity
end
end Qatlib.Papers.Influence26.Sharpness.Revealment
