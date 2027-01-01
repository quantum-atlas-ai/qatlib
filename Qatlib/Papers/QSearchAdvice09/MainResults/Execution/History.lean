/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compiling a terminating classical search policy

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Deterministic
variable {n : ℕ}

/-- The policy sees all answers so far, most recent first. The left
alternative reports a label, and the right alternative queries one. -/
abbrev Policy (n : ℕ) := List Bool → Fin n ⊕ Fin n

/-- Actual stopping semantics, without a prescribed time bound. -/
inductive Stops (p : Policy n) (x : Fin n) : List Bool → Fin n → ℕ → Prop where
  | output {h y} (e : p h = .inl y) : Stops p x h y 0
  | query {h y k i} (e : p h = .inr i)
      (next : Stops p x (decide (i=x)::h) y k) : Stops p x h y (k+1)

/-- A bounded part of the history tree. A default is used on branches
whose query budget ran out without any valid input reaching them. -/
def unroll (p : Policy (n+1)) : ℕ → List Bool → Tree (n+1)
  | 0, _ => .report 0
  | k+1, h =>
    match p h with
    | .inl y => .report y
    | .inr i => .query i (unroll p k (true::h)) (unroll p k (false::h))

/-- A finished history and its exact cost survive every sufficient cutoff. -/
theorem finished {p : Policy (n+1)} {x y : Fin (n+1)} {h : List Bool} {k : ℕ}
    (hr : Stops p x h y k) {l : ℕ} (hl : k < l) :
    run (unroll p l h) (some x) = (y,k) := by
  induction hr generalizing l with
  | output e =>
    cases l with
    | zero => omega
    | succ l => rw [unroll,e];rfl
  | @query h y k i e _ ih =>
    cases l with
    | zero => omega
    | succ l =>
      have ht := ih (show k < l by omega)
      rw [unroll,e]
      by_cases he : i=x <;> simp [he] at ht <;> simp [run,he,ht]

/-- A single finite tree reproduces all the stopping costs of a valid
policy, even when the policy has no uniform bound built into its code. -/
theorem finite_tree {p : Policy (n+1)} {d : Fin (n+1) → ℕ}
    (h : ∀ x, Stops p x [] x (d x)) :
    ∃ t : Tree (n+1), Valid t ∧ ∀ x, (run t (some x)).2 = d x := by
  let b := (∑ x, d x)+1
  have he (x) : run (unroll p b []) (some x) = (x,d x) :=
    finished (h x) (Nat.lt_succ_of_le
      (single_le_sum (f := d) (fun i _ => Nat.zero_le _) (mem_univ x)))
  exact ⟨unroll p b [],fun x => by rw [he],fun x => by rw [he]⟩

/-- The corrected lower bound covers arbitrary deterministic histories. -/
theorem history_lower {p : Policy (n+1)} {d : Fin (n+1) → ℕ}
    (h : ∀ x, Stops p x [] x (d x)) {μ : Fin (n+1) → ℝ}
    (hp : IsProbDist (n+1) μ) (ho : Antitone μ) :
    optimum μ ≤ average μ (fun x => (d x:ℝ)) := by
  obtain ⟨t,ht,he⟩ := finite_tree h
  rw [optimum_eq hp ho,← saving]
  simpa only [he] using lower ht hp ho

end Deterministic

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
