/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.CubeAveraging
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveInfo.ClassicalDefs
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The short-circuit tree on the uniform cube

[Turturean2026], §9.1, pp. 54–55. As in `CubeAveraging`, a false bit represents the positive
sign. The first positive coordinate alone certifies acceptance when it is the first input
coordinate. On a negative first coordinate the tree tests whether the entire suffix is positive.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26
open Qatlib.Papers.Influence26 (Cube card_cube uniformMean)

open scoped BigOperators
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs

/-- Test the specified coordinates in order, returning false at the first negative sign. -/
def allPositiveTree {I : Type} : (n : ℕ) → (Fin n → I) → QueryTree I Bool Bool
  | 0, _ => .leaf true
  | n + 1, indices => .ask (indices 0) fun negative =>
      if negative then .leaf false else allPositiveTree n (fun i => indices i.succ)

/-- Test the first sign and, only when it is negative, test the remaining signs in order. -/
def firstOrAllPositiveTree (n : ℕ) : QueryTree (Fin (n + 1)) Bool Bool :=
  .ask 0 fun negative => if negative then allPositiveTree n Fin.succ else .leaf true

/-- A suffix test accepts exactly when all its specified coordinates are positive. -/
theorem allPositiveTree_accepts {I : Type} (input : I → Bool) (n : ℕ) :
    ∀ indices : Fin n → I, (run input (allPositiveTree n indices)).1 = true ↔
      ∀ j, input (indices j) = false := by
  induction n with
  | zero => simp [allPositiveTree, run]
  | succ n ih =>
    intro indices
    rw [Fin.forall_fin_succ]
    cases head : input (indices 0) <;> simp [allPositiveTree, run, head, ih]

/-- The output from the tree is the disjunction of a positive first sign and an all-positive suffix. -/
theorem firstOrAllPositiveTree_accepts (n : ℕ) (x : Cube (n + 1)) :
    (run x (firstOrAllPositiveTree n)).1 = true ↔
      x 0 = false ∨ ∀ j : Fin n, x j.succ = false := by
  cases head : x 0 <;> simp [firstOrAllPositiveTree, run, head, allPositiveTree_accepts]

/-- Uniform expectations split equally over the two values of the first input bit. -/
private theorem mean_split_first {n : ℕ} (f : Cube (n + 1) → ℝ) :
    uniformMean f =
      (uniformMean (fun x : Cube n => f (Fin.cons true x)) +
       uniformMean (fun x : Cube n => f (Fin.cons false x))) / 2 := by
  classical
  let split : (Bool × Cube n) ≃ Cube (n + 1) :=
    Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  have hs : (∑ x, f x) = ∑ b : Bool × Cube n, f (Fin.cons b.1 b.2) :=
    (Fintype.sum_equiv split (fun b => f (Fin.cons b.1 b.2)) f (fun _ => rfl)).symm
  unfold uniformMean
  rw [hs, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [card_cube, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hn]
  push_cast
  ring

/-- Number of suffix coordinates read, including the negative bit at which a scan stops. -/
private def suffixReads : (n : ℕ) → Cube n → ℕ
  | 0, _ => 0
  | n + 1, x => if x 0 then 1 else suffixReads n (Fin.tail x) + 1

/-- The read count of the actual Public query-tree interpreter equals the short-circuit cost. -/
private theorem run_allPositiveTree_reads {I : Type} (input : I → Bool) (n : ℕ) :
    ∀ indices : Fin n → I, (run input (allPositiveTree n indices)).2 =
      suffixReads n (fun i => input (indices i)) := by
  induction n with
  | zero => intro indices; rfl
  | succ n ih =>
    intro indices
    cases head : input (indices 0) <;> simp [allPositiveTree, run, suffixReads, head, ih]; rfl

/-- Adding one query on every suffix input adds one to its uniform mean cost. -/
private theorem mean_add_one {n : ℕ} (f : Cube n → ℝ) :
    uniformMean (fun x => f x + 1) = uniformMean f + 1 := by
  unfold uniformMean
  simp [Finset.sum_add_distrib, add_div]

/-- The mean suffix cost satisfies the first-sign recurrence, including the empty suffix. -/
private theorem mean_suffixReads (n : ℕ) :
    uniformMean (fun x : Cube n => (suffixReads n x : ℝ)) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [suffixReads, uniformMean]
  | succ n ih =>
    rw [mean_split_first]
    simp only [suffixReads, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false,
      ite_true, Nat.cast_one, Nat.cast_add]
    rw [mean_add_one, ih]
    simp [uniformMean, pow_succ]; ring

/-- On a uniformly random input of length n+1, the tree makes exactly 2 − (1/2)^n queries on average. -/
theorem firstOrAllPositiveTree_expected_queries (n : ℕ) :
    uniformMean (fun x : Cube (n + 1) => ((run x (firstOrAllPositiveTree n)).2 : ℝ)) =
      2 - (1 / 2 : ℝ) ^ n := by
  rw [mean_split_first]
  simp only [firstOrAllPositiveTree, run, Fin.cons_zero, Bool.false_eq_true, ite_false, ite_true,
    run_allPositiveTree_reads, Fin.cons_succ, Nat.cast_add, Nat.cast_one, zero_add]
  rw [mean_add_one, mean_suffixReads]
  simp [uniformMean]; ring

end Qatlib.Papers.Influence26
