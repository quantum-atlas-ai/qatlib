/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator

@[expose] public section

/-!
# Derandomizing coordinatewise decision-tree simulation

The fixed-randomness step of [GirishMittalNehoranRaz2026], Lemma 2.3 ([arXiv v1](https://arxiv.org/html/2609.35327v1#S2)), turns a randomized simulation into a
deterministic one. We take the independent random table and its law as input. Adaptive
queries to the simulated record become queries to the corresponding bit, so neither the
depth nor the mean absolute error increases. Realizing a given joint law by such a table
is separate from this result.
-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.AADistrib26

/-- An adaptive deterministic query tree with finite-alphabet responses and real-valued leaves. -/
inductive ResponseTree (n : ℕ) (α : Type) where
  | leaf (value : ℝ)
  | query (address : Fin n) (branch : α → ResponseTree n α)

/-- Evaluate a tree against a fixed input record. -/
def ResponseTree.eval {n : ℕ} {α : Type} (input : Fin n → α) : ResponseTree n α → ℝ
  | .leaf value => value
  | .query i branch => (branch (input i)).eval input

/-- Bound the number of queries by the maximum number of query nodes on a path. -/
def ResponseTree.depth {n : ℕ} {α : Type} [Fintype α] : ResponseTree n α → ℕ
  | .leaf _ => 0
  | .query _ branch => 1 + Finset.univ.sup (fun a => (branch a).depth)

/-- Replace every query by one bit query followed by a lookup in the fixed response table. -/
def ResponseTree.fixResponses {n : ℕ} {α : Type} (table : Fin n → Bool → α) :
    ResponseTree n α → ResponseTree n Bool
  | .leaf value => .leaf value
  | .query i branch => .query i (fun b => (branch (table i b)).fixResponses table)

/-- The specialized tree evaluates the original tree on the looked-up response record. -/
theorem ResponseTree.eval_fixResponses {n : ℕ} {α : Type} (tree : ResponseTree n α)
    (table : Fin n → Bool → α) (x : Fin n → Bool) :
    (tree.fixResponses table).eval x = tree.eval (fun i => table i (x i)) := by
  induction tree with
  | leaf => rfl
  | query i branch ih => exact ih (table i (x i))

/-- Specializing to a fixed table does not increase the worst-case query budget. -/
theorem ResponseTree.depth_fixResponses_le {n : ℕ} {α : Type} [Fintype α]
    (tree : ResponseTree n α) (table : Fin n → Bool → α) :
    (tree.fixResponses table).depth ≤ tree.depth := by
  induction tree with
  | leaf => rfl
  | query i branch ih =>
    unfold fixResponses depth
    apply Nat.add_le_add_left
    exact Finset.sup_le fun b _ =>
      (ih (table i b)).trans
        (Finset.le_sup (f := fun a => (branch a).depth) (Finset.mem_univ (table i b)))

open Finset in
/-- A fixed table of positive probability yields a bit-only tree whose mean absolute error
is at most that of the independently seeded simulation, without increasing its depth. -/
theorem exists_bit_tree_error_le {n : ℕ} {α Ω : Type} [Fintype α]
    [Fintype Ω] (seed : FinDist Ω)
    (input : FinDist (Fin n → Bool)) (table : Ω → Fin n → Bool → α)
    (tree : ResponseTree n α) (target : (Fin n → Bool) → ℝ) :
    ∃ ω, 0 < seed.prob ω ∧
      (tree.fixResponses (table ω)).depth ≤ tree.depth ∧
      input.expect (fun x => |(tree.fixResponses (table ω)).eval x - target x|) ≤
        input.expect (fun x => seed.expect
          (fun s => |tree.eval (fun i => table s i (x i)) - target x|)) := by
  let loss (ω : Ω) :=
    input.expect (fun x => |(tree.fixResponses (table ω)).eval x - target x|)
  have hmean : seed.expect loss =
      input.expect (fun x => seed.expect
        (fun s => |tree.eval (fun i => table s i (x i)) - target x|)) := by
    simp only [FinDist.expect, loss, ResponseTree.eval_fixResponses, mul_sum]
    rw [sum_comm]
    congr 1
    ext x
    congr 1
    ext s
    ring
  rw [← hmean]
  change ∃ ω, 0 < seed.prob ω ∧ _ ∧ loss ω ≤ seed.expect loss
  by_contra! h
  have hex : ∃ ω, 0 < seed.prob ω := by
    by_contra! hn
    have hz (ω) : seed.prob ω = 0 := le_antisymm (hn ω) (seed.nonneg ω)
    have hs := seed.sum_one
    simp [hz] at hs
  obtain ⟨ω, hω⟩ := hex
  have less (s) (hs : 0 < seed.prob s) : seed.expect loss < loss s :=
    h s hs (tree.depth_fixResponses_le _)
  have hstrict : (∑ s, seed.prob s * seed.expect loss) < ∑ s, seed.prob s * loss s :=
    sum_lt_sum
      (fun s _ => by
        rcases (seed.nonneg s).eq_or_lt with hz | hp
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (less s hp).le hp.le)
      ⟨ω, mem_univ _, mul_lt_mul_of_pos_left (less ω hω) hω⟩
  rw [← sum_mul, seed.sum_one, one_mul, ← FinDist.expect] at hstrict
  exact lt_irrefl _ hstrict

end Qatlib.Papers.AADistrib26
