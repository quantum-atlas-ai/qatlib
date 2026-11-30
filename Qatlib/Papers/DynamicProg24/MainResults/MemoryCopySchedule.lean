/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin

/-!
# Root-state copy schedule for quantum dynamic programming

[SonEtAl2024QuantumDP], equation (7) and its resource analysis, in
[arXiv:2403.09187v2](https://arxiv.org/abs/2403.09187v2).
An output at one level uses one working state and a distinct state for
each memory-usage query. Copy paths assign disjoint root inputs to these
preparations. The resource formulas count root inputs, total queries,
and query depth for a supplied sequence of per-level query budgets.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.DynamicProg24

/-- A root input in the recursive preparation tree. At each level the first
index chooses either the working-state preparation or one memory preparation. -/
def CopyPath (M : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin (M n + 1) × CopyPath M n

instance instFintypeCopyPath (M : ℕ → ℕ) : (n : ℕ) → Fintype (CopyPath M n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := instFintypeCopyPath M n
    inferInstanceAs (Fintype (Fin (M n + 1) × CopyPath M n))

/-- Distinct working or memory preparations at the top level cannot use the
same root input, even when they use the same path below that level. -/
theorem child_root_inputs_disjoint (M : ℕ → ℕ) (n : ℕ) {i j : Fin (M n + 1)}
    (hij : i ≠ j) (p q : CopyPath M n) :
    ((i, p) : CopyPath M (n + 1)) ≠ (j, q) := by
  intro h
  exact hij (congrArg Prod.fst h)

/-- Run a recursive schedule using one working input and a separately
prepared input for every memory-usage query. The supplied step is responsible
for the semantics of the queries on its input state type. -/
def evaluateCopies {S : Type*} (M : ℕ → ℕ)
    (step : (n : ℕ) → S → (Fin (M n) → S) → S) :
    (n : ℕ) → (CopyPath M n → S) → S
  | 0, inputs => inputs ()
  | n + 1, inputs =>
    step n (evaluateCopies M step n (fun p => inputs (0, p)))
      (fun j => evaluateCopies M step n (fun p => inputs (j.succ, p)))

/-- The number of root inputs multiplies by the number of preparations
in the newest level. -/
private theorem card_copyPath_succ (M : ℕ → ℕ) (n : ℕ) :
    Fintype.card (CopyPath M (n + 1)) = (M n + 1) * Fintype.card (CopyPath M n) := by
  change Fintype.card (Fin (M n + 1) × CopyPath M n) = _
  rw [Fintype.card_prod, Fintype.card_fin]

/-- The exact number of distinct root inputs is the product of one working
copy plus the memory-usage query count at each level. -/
theorem root_copy_count (M : ℕ → ℕ) (n : ℕ) :
    Fintype.card (CopyPath M n) = ∏ k ∈ Finset.range n, (M k + 1) := by
  induction n with
  | zero =>
    change 1 = _
    simp
  | succ n ih =>
    rw [card_copyPath_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

/-- Count all memory-usage queries in the preparation tree, including queries
in sibling preparations that run in parallel. -/
def memoryCalls (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (M n + 1) * memoryCalls M n + M n

/-- The depth in memory-usage queries when all child preparations run in parallel. -/
def memoryDepth (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => memoryDepth M n + M n

/-- Each memory-usage query accounts for one additional root input in the full schedule.
The total number of queries plus one equals the leaf count. -/
theorem memory_calls_add_one (M : ℕ → ℕ) (n : ℕ) :
    memoryCalls M n + 1 = Fintype.card (CopyPath M n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [memoryCalls, card_copyPath_succ, ← ih, Nat.mul_add, Nat.mul_one]
    omega

/-- With parallel child preparations, query depth adds over recursion levels. -/
theorem memory_depth_eq_sum (M : ℕ → ℕ) (n : ℕ) :
    memoryDepth M n = ∑ k ∈ Finset.range n, M k := by
  induction n with
  | zero => simp [memoryDepth]
  | succ n ih => rw [memoryDepth, Finset.sum_range_succ, ih]

/-- With a constant budget of `m` memory-usage queries per step, the root-state copy
count is `(m+1)^n` and the query depth is `n*m`. -/
theorem constant_schedule_resources (m n : ℕ) :
    Fintype.card (CopyPath (fun _ => m) n) = (m + 1) ^ n ∧
      memoryDepth (fun _ => m) n = n * m := by
  constructor
  · simp [root_copy_count]
  · induction n with
    | zero => simp [memoryDepth]
    | succ n ih => rw [memoryDepth, ih, Nat.succ_mul]

end Qatlib.Papers.DynamicProg24
