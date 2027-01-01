/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.ParentCircuit

@[expose] public section

/-!
# Recursive evaluation of alternating AND-OR trees

This is the recursive tree class from [HoyerMoscaDeWolf2003, pp. 7–8].
Each node has positive fanout and children of equal depth and equal
leaf count. Their internal shapes and workspace types may differ.
Leaf labels may repeat, so distinct-variable trees are included.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath

variable {L I : Type}

/-- Alternating trees indexed by their number of internal levels, number
of leaf occurrences, root connective and Boolean semantics. True is OR,
false is AND, and a leaf is admissible at either polarity. -/
inductive Alternating (L : Type) : ℕ → ℕ → Bool → ((L → Bool) → Bool) → Prop where
  | leaf (i : L) (p : Bool) : Alternating L 0 1 p (fun x => x i)
  | node {d n m : ℕ} (p : Bool) (hn : 0 < n) (f : Fin n → (L → Bool) → Bool)
      (subtrees : ∀ i, Alternating L d m (!p) (f i)) :
      Alternating L (d+1) (n*m) p (Evaluator.aggregate p f)

namespace Alternating

variable {d N : ℕ} {p : Bool} {f : (L → Bool) → Bool}

/-- Every such tree has a leaf label for initializing a query register. -/
theorem nonempty (h : Alternating L d N p f) : Nonempty L := by
  induction h with
  | leaf i _ => exact ⟨i⟩
  | node p hn f _ ih => exact ih ⟨0, hn⟩

/-- Construct a coherent bounded-error evaluator on the whole leaf set.
The cost is the number of routed layers before compilation to XOR queries. -/
theorem evaluator (h : Alternating L d N p f) :
    ∃ P : Evaluator L, P.computes f ∧ (P.cost : ℝ) ≤ budget ^ d * Real.sqrt N := by
  obtain ⟨a⟩ := h.nonempty
  induction h with
  | leaf i p =>
    refine ⟨Evaluator.leaf i, fun x => ?_, ?_⟩
    · rw [Evaluator.leaf_exact]
      norm_num
    simp [Evaluator.leaf]
  | @node d n m p hn f _ ih =>
    choose P hp hc using ih
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨Evaluator.parent P p a i₀, Evaluator.parent_computes P p a i₀ f hp, ?_⟩
    refine (Evaluator.parent_cost P p a i₀ hc).trans_eq ?_
    rw [Fintype.card_fin, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_succ]
    ring

end Alternating

variable [Fintype L] [DecidableEq L]

/-- A standard bit-query algorithm with its own dedicated output bit
and one address-response pair. Only the oracle may depend on the input. -/
structure TreeAlgorithm (L : Type) [Fintype L] [DecidableEq L] where
  /-- Workspace labels, excluding output and query registers. -/
  Record : Type
  /-- Finite workspace. -/
  [finite : Fintype Record]
  /-- Equality of workspace labels is decidable. -/
  [equal : DecidableEq Record]
  /-- Blank data label. -/
  seed : Record
  /-- Initial address. -/
  address : L
  /-- Number of standard XOR queries. -/
  calls : ℕ
  /-- The full standard query matrix. -/
  run : (L → Bool) → Gate ((Record × Bool) × L × Bool)
  /-- Certificate that every input-dependent operation is a standard XOR query. -/
  word : Queries L (Record × Bool) calls run

attribute [instance] TreeAlgorithm.finite TreeAlgorithm.equal

/-- Distributional correctness refers to the dedicated bit read from the
final column after starting data and query registers in their blank state. -/
def TreeAlgorithm.computes (A : TreeAlgorithm L) (f : (L → Bool) → Bool) : Prop :=
  ∀ x, mass (fun z => A.run x z ((A.seed,false),A.address,false))
    (fun z => decide (z.1.2 ≠ f x)) ≤ 1 / 10

/-- Compile a coherent evaluator to a standard bit-query algorithm.
The final Boolean output is copied reversibly onto a designated bit. -/
theorem Evaluator.toStandard {P : Evaluator L} {f : (L → Bool) → Bool}
    (h : P.computes f) (a : L) :
    ∃ A : TreeAlgorithm L, A.computes f ∧ A.calls = 2 * P.cost := by
  obtain ⟨D,hq,hc⟩ := (P.routes.write P.read).compile a
  refine ⟨⟨P.Record, P.seed, a, 2 * P.cost, D, hq⟩, fun x => ?_, rfl⟩
  have he := (hc x).measure (P.seed,false) (fun z => decide (z.2 ≠ f x))
  exact he.trans_le ((write_measure (P.run x) P.seed P.read (fun b => decide (b ≠ f x))).trans_le
    (h x))

/-- Every alternating tree with d levels on N leaf occurrences has a single
standard XOR-query circuit with at most 2 · 320000^d √N queries and
two-sided error at most 1/10, uniformly over all Boolean inputs. -/
theorem and_or_tree {d N : ℕ} {p : Bool} {f : (L → Bool) → Bool}
    (h : Alternating L d N p f) :
    ∃ A : TreeAlgorithm L, A.computes f ∧
      (A.calls : ℝ) ≤ 2 * budget ^ d * Real.sqrt N := by
  obtain ⟨P,hp,hc⟩ := h.evaluator
  obtain ⟨a⟩ := h.nonempty
  obtain ⟨A,hA,he⟩ := Evaluator.toStandard hp a
  refine ⟨A,hA,?_⟩
  rw [he, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end Qatlib.Papers.BndErrSearch03.MainResults.Search
