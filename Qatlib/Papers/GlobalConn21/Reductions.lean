/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Access.GraphQuery.GlobalResponses
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Oracle reductions and path certificates for connectivity

For [AuzaLee21], Sections 5.2–5.3, three cut values recover a cross value, and a
masked BIS input implements one OR query on a master response. Section 6 uses
arbitrary real linear queries on nonnegative edge weights. Every executed path of
a correct deterministic linear-query tree supplies a certificate. A finite
distribution over correct trees inherits the path lower bound in expectation.

The [locked paper](https://arxiv.org/pdf/2109.02115v1) obtains spanning-forest
algorithms from quantum readout and row recovery, and a numerical connectivity
lower bound from the cut rank of a cycle. Those arguments are outside this file.
-/

open scoped BigOperators
open Qatlib.Foundations.GraphQuery.GlobalResponses

namespace Qatlib.Papers.GlobalConn21.Reductions

variable {V : Type*} [DecidableEq V]

/-- Section 5.2 of [AuzaLee21]: recover a cross response from three cut responses. -/
theorem cross_eq_three_cuts [Fintype V] (G : WeightedGraph V) (q : DisjointShores V) :
    cross G q = (cut G q.left + cut G q.right - cut G (q.left ∪ q.right)) / 2 := by
  let T := (q.left ∪ q.right)ᶜ
  have hdisj : ∀ i ∈ q.left, i ∉ q.right :=
    fun _ hi hj => Finset.disjoint_left.mp q.disjoint hi hj
  have hR : q.leftᶜ = q.right ∪ T := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_union, T]
    by_cases hi : i ∈ q.left
    · simp [hi, hdisj i hi]
    · by_cases hj : i ∈ q.right <;> simp [hi, hj]
  have hS : q.rightᶜ = q.left ∪ T := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_union, T]
    by_cases hi : i ∈ q.left
    · simp [hi, hdisj i hi]
    · simp [hi]
  have hRT : Disjoint q.left T := by
    refine Finset.disjoint_left.mpr fun i hi => ?_
    simp [T, hi]
  have hST : Disjoint q.right T := by
    refine Finset.disjoint_left.mpr fun i hi => ?_
    simp [T, hi]
  have hUnion : rectangle G (q.left ∪ q.right) T =
      rectangle G q.left T + rectangle G q.right T := by
    rw [rectangle_comm G (q.left ∪ q.right), rectangle_union_right _ _ _ _ q.disjoint,
      rectangle_comm G T q.left, rectangle_comm G T q.right]
  change cross G q =
    (rectangle G q.left q.leftᶜ + rectangle G q.right q.rightᶜ -
      rectangle G (q.left ∪ q.right) T) / 2
  rw [hR, hS, rectangle_union_right _ _ _ _ hST, rectangle_union_right _ _ _ _ hRT,
    hUnion, rectangle_comm G q.right q.left, cross]
  linarith

/-- Section 5.3 of [AuzaLee21]: a single masked BIS response implements an OR query. -/
theorem or_master_iff_bis (G : WeightedGraph V) (R S : Finset V) :
    OrResponse (Master G S) R ↔ Bis G (maskedShores R S) := by
  have hnonneg : ∀ i ∈ R, 0 ≤ restrictedMatvec G S i := by
    intro i _
    by_cases hi : i ∈ S <;> simp [restrictedMatvec, hi, matvec_nonneg]
  unfold OrResponse Bis Master
  rw [← sum_restricted_eq_cross]
  exact (Finset.sum_pos_iff_of_nonneg hnonneg).symm

/-- An adaptive program whose query asks for an OR of selected master-response entries. -/
inductive MasterOrTree (V Result : Type*) where
  | stop (result : Result)
  | ask (rows sources : Finset V) (next : Bool → MasterOrTree V Result)

/-- Execute the program with a Boolean oracle, recording the length of the executed path. -/
def MasterOrTree.run {Result : Type*} (answer : Finset V → Finset V → Bool) :
    MasterOrTree V Result → Result × ℕ
  | .stop result => (result, 0)
  | .ask rows sources next =>
      let result := (next (answer rows sources)).run answer
      (result.1, result.2 + 1)

open scoped Classical in
/-- An adaptive OR program follows the same branches and uses exactly one masked BIS call
per executed OR call. The tree is an input, so the statement also applies to early stops. -/
theorem MasterOrTree.bis_run_eq {Result : Type*} (tree : MasterOrTree V Result)
    (G : WeightedGraph V) :
    tree.run (fun R S => decide (Bis G (maskedShores R S))) =
      tree.run (fun R S => decide (OrResponse (Master G S) R)) := by
  congr 1
  funext R S
  have hiff := or_master_iff_bis G R S
  by_cases h : OrResponse (Master G S) R
  · simp [h, hiff.mp h]
  · have hbis : ¬Bis G (maskedShores R S) := fun hb => h (hiff.mpr hb)
    simp [h, hbis]

/-- An exact real linear query forms the dot product with the edge-weight vector. -/
noncomputable def linearAnswer {E : Type*} [Fintype E] (q w : E → ℝ) : ℝ :=
  ∑ e, q e * w e

/-- A deterministic query tree with continuations indexed by exact real answers. -/
inductive LinearTree (E Result : Type*) where
  | stop (result : Result)
  | ask (q : E → ℝ) (next : ℝ → LinearTree E Result)

variable {E Result : Type*} [Fintype E]

/-- Execute a tree using exact real linear responses. -/
noncomputable def LinearTree.run (w : E → ℝ) : LinearTree E Result → Result
  | .stop value => value
  | .ask q next => (next (linearAnswer q w)).run w

/-- Record the queries on the actual execution path, in order. -/
noncomputable def LinearTree.path (w : E → ℝ) (tree : LinearTree E Result) : List (E → ℝ) :=
  match tree with
  | .stop _ => []
  | .ask q next => q :: (next (linearAnswer q w)).path w

/-- Agreement on every query on the first input's path forces the same final answer. -/
theorem LinearTree.run_eq_of_path_agreement (tree : LinearTree E Result) (w z : E → ℝ)
    (h : ∀ q ∈ tree.path w, linearAnswer q w = linearAnswer q z) : tree.run w = tree.run z := by
  induction tree with
  | stop value => rfl
  | ask q next ih =>
      have hq : linearAnswer q w = linearAnswer q z := h q (by simp [LinearTree.path])
      simp only [LinearTree.run]
      rw [← hq]
      exact ih _ fun p hp => h p (by simp [LinearTree.path, hp])

/-- A list certifies a problem value if all admissible agreeing weights have the same value. -/
def IsCertificate (admissible : (E → ℝ) → Prop) (problem : (E → ℝ) → Result)
    (w : E → ℝ) (qs : List (E → ℝ)) : Prop :=
  ∀ z, admissible z → (∀ q ∈ qs, linearAnswer q w = linearAnswer q z) →
    problem w = problem z

/-- The transcript of a correct tree on an admissible input certifies its problem value. -/
theorem LinearTree.path_isCertificate (tree : LinearTree E Result)
    (admissible : (E → ℝ) → Prop) (problem : (E → ℝ) → Result) (w : E → ℝ)
    (hw : admissible w) (correct : ∀ z, admissible z → tree.run z = problem z) :
    IsCertificate admissible problem w (tree.path w) := by
  intro z hz h
  rw [← correct w hw, ← correct z hz]
  exact tree.run_eq_of_path_agreement w z h

/-- Finite-distribution case of Lemma 18 of [AuzaLee21], given a certificate size lower bound. -/
theorem le_expected_queries_of_certificate_bound {Seed : Type*} [Fintype Seed]
    (trees : Seed → LinearTree E Result) (p : Seed → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hpSum : ∑ s, p s = 1)
    (admissible : (E → ℝ) → Prop) (problem : (E → ℝ) → Result) (w : E → ℝ)
    (hw : admissible w) (correct : ∀ s z, admissible z → (trees s).run z = problem z)
    (k : ℕ) (bound : ∀ qs, IsCertificate admissible problem w qs → k ≤ qs.length) :
    (k : ℝ) ≤ ∑ s, p s * ((trees s).path w).length := by
  calc
    (k : ℝ) = ∑ s, p s * (k : ℝ) := by rw [← Finset.sum_mul, hpSum, one_mul]
    _ ≤ ∑ s, p s * ((trees s).path w).length := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hp s)
      exact_mod_cast bound _ ((trees s).path_isCertificate admissible problem w hw (correct s))

end Qatlib.Papers.GlobalConn21.Reductions
