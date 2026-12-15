/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Encoding.BitWordCompiler.CanonicalCodec.BitWordCompiler
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # Stack materialization and cleanup costs

The potential of a finite set of binary stacks is the sum of `n² + 2n` over their heights.
Each statement's shared-head scan clock bounds the change in either direction. A successful
run from empty selected banks therefore pays for materialization, and clearing the same banks
again pays for the reverse change. Unselected banks can hold arbitrary data. The bound is
specific to this stack clock and cost model.
-/

public section

set_option autoImplicit false

namespace Qatlib.Concepts.BitWordCompiler.StackCost

open Turing Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open scoped BigOperators

/-- Sweep potential of one bank of height `n`. -/
private abbrev heightPotential (n : ℕ) : ℕ := n ^ 2 + 2 * n

/-- Pushing one bit raises the potential by the clock charge of that push. -/
private theorem heightPotential_succ (n : ℕ) :
    heightPotential (n + 1) = heightPotential n + (2 * n + 3) := by
  unfold heightPotential
  ring

/-- The sweep potential of the chosen banks, independently of other frame banks. -/
@[expose] def stackSweepPotential {K : Type} (banks : Finset K) (S : K → List Bool) : ℕ :=
  ∑ k ∈ banks, ((S k).length ^ 2 + 2 * (S k).length)

/-- Updating a selected bank replaces only its own contribution to the sum. -/
private theorem stackSweepPotential_update {K : Type} [DecidableEq K]
    (banks : Finset K) (S : K → List Bool) (k : K) (xs : List Bool)
    (hk : k ∈ banks) :
    stackSweepPotential banks (Function.update S k xs) + heightPotential (S k).length =
      stackSweepPotential banks S + heightPotential xs.length := by
  have he : stackSweepPotential (banks.erase k) (Function.update S k xs) =
      stackSweepPotential (banks.erase k) S := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hBefore : stackSweepPotential (banks.erase k) S + heightPotential (S k).length =
      stackSweepPotential banks S :=
    Finset.sum_erase_add banks (fun j => heightPotential (S j).length) hk
  have hAfter : stackSweepPotential (banks.erase k) (Function.update S k xs) +
      heightPotential xs.length = stackSweepPotential banks (Function.update S k xs) := by
    calc
      _ = stackSweepPotential (banks.erase k) (Function.update S k xs) +
          heightPotential (Function.update S k xs k).length := by rw [Function.update_self]
      _ = _ := Finset.sum_erase_add banks
        (fun j => heightPotential (Function.update S k xs j).length) hk
  rw [← hBefore, ← hAfter, he]
  ac_rfl

/-- The single-bank bound controls both changes in the selected sum. -/
private theorem update_bounded {K : Type} [DecidableEq K]
    (banks : Finset K) (S : K → List Bool) (k : K) (xs : List Bool) (cost : ℕ)
    (h : heightPotential xs.length ≤ heightPotential (S k).length + cost ∧
      heightPotential (S k).length ≤ heightPotential xs.length + cost) :
    stackSweepPotential banks (Function.update S k xs) ≤ stackSweepPotential banks S + cost ∧
      stackSweepPotential banks S ≤ stackSweepPotential banks (Function.update S k xs) + cost := by
  by_cases hk : k ∈ banks
  · have he := stackSweepPotential_update banks S k xs hk
    constructor <;> omega
  · have he : stackSweepPotential banks (Function.update S k xs) = stackSweepPotential banks S := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ k := fun h => hk (h ▸ hj)
      rw [Function.update_of_ne hne]
    rw [he]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- One actual stack statement pays for both directions of selected-bank potential change. -/
theorem stackClock_bounds_sweep_potential {K Λ σ : Type} [DecidableEq K]
    (banks : Finset K) (q : TM2.Stmt (fun _ : K => Bool) Λ σ)
    (v : σ) (S : K → List Bool) :
    stackSweepPotential banks (TM2.stepAux q v S).stk ≤
        stackSweepPotential banks S + stackClock q v S ∧
      stackSweepPotential banks S ≤
        stackSweepPotential banks (TM2.stepAux q v S).stk + stackClock q v S := by
  induction q generalizing v S with
  | push k f q ih =>
    let xs := f v :: S k
    let cost := 2 * (S k).length + 3
    have hs : heightPotential xs.length ≤ heightPotential (S k).length + cost ∧
        heightPotential (S k).length ≤ heightPotential xs.length + cost := by
      dsimp only [xs, cost, List.length_cons]
      rw [heightPotential_succ]
      constructor <;> omega
    obtain ⟨h₁, h₂⟩ := update_bounded banks S k xs cost hs
    obtain ⟨h₃, h₄⟩ := ih v (Function.update S k xs)
    change stackSweepPotential banks (TM2.stepAux q v (Function.update S k xs)).stk ≤
        stackSweepPotential banks S + (cost + stackClock q v (Function.update S k xs)) ∧
      stackSweepPotential banks S ≤
        stackSweepPotential banks (TM2.stepAux q v (Function.update S k xs)).stk +
          (cost + stackClock q v (Function.update S k xs))
    constructor <;> omega
  | pop k f q ih =>
    let xs := (S k).tail
    let cost := (S k).length + xs.length + 2
    have hs : heightPotential xs.length ≤ heightPotential (S k).length + cost ∧
        heightPotential (S k).length ≤ heightPotential xs.length + cost := by
      dsimp only [xs, cost]
      cases hk : S k with
      | nil => simp
      | cons x rest =>
        simp only [List.tail_cons, List.length_cons, heightPotential_succ]
        constructor <;> omega
    let w := f v (S k).head?
    obtain ⟨h₁, h₂⟩ := update_bounded banks S k xs cost hs
    obtain ⟨h₃, h₄⟩ := ih w (Function.update S k xs)
    change stackSweepPotential banks (TM2.stepAux q w (Function.update S k xs)).stk ≤
        stackSweepPotential banks S + (cost + stackClock q w (Function.update S k xs)) ∧
      stackSweepPotential banks S ≤
        stackSweepPotential banks (TM2.stepAux q w (Function.update S k xs)).stk +
          (cost + stackClock q w (Function.update S k xs))
    constructor <;> omega
  | peek k f q ih =>
    obtain ⟨h₁, h₂⟩ := ih (f v (S k).head?) S
    simp only [TM2.stepAux, stackClock]
    constructor <;> omega
  | load f q ih =>
    exact ih (f v) S
  | branch f a b iha ihb =>
    cases h : f v
    · simpa only [TM2.stepAux, stackClock, h, Bool.cond_false, Bool.false_eq_true, ite_false]
        using ihb v S
    · simpa only [TM2.stepAux, stackClock, h, Bool.cond_true, ite_true]
        using iha v S
  | goto f => simp [stackClock, TM2.stepAux]
  | halt => simp [stackClock, TM2.stepAux]

/-- Both directions of change in the selected-bank potential are bounded by the
actual accumulated clock of the successful run. Banks outside the selection
may contain arbitrary data. -/
theorem stackRunClock_bounds_sweep_potential {K Λ σ : Type} [DecidableEq K]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (banks : Finset K)
    (ticks : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (run : stackRun M ticks first = some last) :
    stackSweepPotential banks last.stk ≤ stackSweepPotential banks first.stk +
        stackRunClock M ticks first ∧
      stackSweepPotential banks first.stk ≤ stackSweepPotential banks last.stk +
        stackRunClock M ticks first := by
  induction ticks generalizing first with
  | zero =>
    have same : first = last := Option.some.inj run
    subst first
    simp [stackRunClock]
  | succ t ih =>
    rcases first with ⟨l, v, S⟩
    cases l with
    | none => simp [stackRun, TM2.step] at run
    | some l =>
      let next := TM2.stepAux (M l) v S
      have step : TM2.step M ⟨some l, v, S⟩ = some next := rfl
      have rest : stackRun M t next = some last := by
        simpa only [stackRun, step, Option.bind_some] using run
      obtain ⟨h₁, h₂⟩ := stackClock_bounds_sweep_potential banks (M l) v S
      obtain ⟨h₃, h₄⟩ := ih next rest
      change stackSweepPotential banks next.stk ≤ _ at h₁
      change stackSweepPotential banks S ≤ stackSweepPotential banks next.stk + _ at h₂
      simp only [stackRunClock, step]
      constructor <;> omega

/-- Selected banks contribute zero potential when they are empty. -/
theorem stackSweepPotential_eq_zero_of_empty {K : Type} (banks : Finset K) (S : K → List Bool)
    (empty : ∀ k ∈ banks, S k = []) :
    stackSweepPotential banks S = 0 := by
  unfold stackSweepPotential
  apply Finset.sum_eq_zero
  intro k hk
  simp [empty k hk]

/-- A checkpoint with `m` bits across `b` banks has potential at least
`m * (m + 2 * b) / b` when `b` is positive. -/
theorem stackSweepPotential_ge_materialized_bits {K : Type} (banks : Finset K) (S : K → List Bool) :
    let m := ∑ k ∈ banks, (S k).length
    m * (m + 2 * banks.card) ≤ banks.card * stackSweepPotential banks S := by
  dsimp only
  let size (k : K) := (S k).length
  let m := ∑ k ∈ banks, size k
  let q := ∑ k ∈ banks, (size k) ^ 2
  have hC : m ^ 2 ≤ banks.card * q := by
    simpa [m, q] using Finset.sum_mul_sq_le_sq_mul_sq banks (fun _ : K => (1 : ℕ)) size
  have hp : stackSweepPotential banks S = q + 2 * m := by
    simp only [stackSweepPotential, Finset.sum_add_distrib,
      Finset.mul_sum, q, m, size]
  change m * (m + 2 * banks.card) ≤ banks.card * stackSweepPotential banks S
  rw [hp]
  calc
    m * (m + 2 * banks.card) = m ^ 2 + banks.card * (2 * m) := by ring
    _ ≤ banks.card * q + banks.card * (2 * m) := Nat.add_le_add_right hC _
    _ = banks.card * (q + 2 * m) := by ring

/-- Materializing a total of `m` bits on `b` initially empty charged banks
costs at least `m * (m + 2*b) / b` when `b > 0`. The form without division
also covers the empty bank selection. -/
theorem stackRunClock_materialization {K Λ σ : Type} [DecidableEq K]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (banks : Finset K)
    (ticks : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (run : stackRun M ticks first = some last) (empty : ∀ k ∈ banks, first.stk k = []) :
    let m := ∑ k ∈ banks, (last.stk k).length
    m * (m + 2 * banks.card) ≤ banks.card * stackRunClock M ticks first := by
  have hpot := (stackRunClock_bounds_sweep_potential M banks ticks first last run).1
  rw [stackSweepPotential_eq_zero_of_empty banks first.stk empty, zero_add] at hpot
  exact (stackSweepPotential_ge_materialized_bits banks last.stk).trans (Nat.mul_le_mul_left _ hpot)

/-- Materializing and then clearing the same banks pays twice the checkpoint
potential, including on executions that do additional work between the cuts. -/
theorem stackRunClock_materialize_and_clear {K Λ σ : Type} [DecidableEq K]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (banks : Finset K)
    (a b : ℕ) (first mid last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (init : stackRun M a first = some mid) (finish : stackRun M b mid = some last)
    (emptyFirst : ∀ k ∈ banks, first.stk k = [])
    (emptyLast : ∀ k ∈ banks, last.stk k = []) :
    let m := ∑ k ∈ banks, (mid.stk k).length
    2 * (m * (m + 2 * banks.card)) ≤ banks.card * stackRunClock M (a + b) first := by
  have f := (stackRunClock_bounds_sweep_potential M banks a first mid init).1
  have g := (stackRunClock_bounds_sweep_potential M banks b mid last finish).2
  rw [stackSweepPotential_eq_zero_of_empty banks first.stk emptyFirst, zero_add] at f
  rw [stackSweepPotential_eq_zero_of_empty banks last.stk emptyLast, zero_add] at g
  rw [clock_add M a b first mid init]
  have h := Nat.mul_le_mul_left banks.card (Nat.add_le_add f g)
  have h' := Nat.mul_le_mul_left 2 (stackSweepPotential_ge_materialized_bits banks mid.stk)
  exact h'.trans (by
    simpa only [two_mul, Nat.mul_add] using h)

end Qatlib.Concepts.BitWordCompiler.StackCost
