/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.HistorySlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A chronological unitary product for delayed measurement

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

/-- All steps before a given depth. -/
def previous (q n : ℕ) := Finset.univ.filter (fun k : Fin q => k.val < n)

/-- The next step inserts a new and previously unused label. -/
theorem next_set (h : n < q) :
    previous q (n+1) = insert (⟨n,h⟩ : Fin q) (previous q n) := by
  ext k
  simp [previous,Fin.ext_iff]
  omega

variable [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]

/-- The first n steps of the fixed circuit, capped at q. -/
def circuit (R : Record q C) (M : I → Bool) (ψ : QState I) : ℕ → Matrix (C × I) (C × I) ℂ
  | 0 => 1
  | n+1 => if h : n < q then step R ⟨n,h⟩ M ψ * circuit R M ψ n else circuit R M ψ n

/-- Every prefix acts unitarily on every input, including occupied work bits. -/
theorem unitary (R : Record q C) (M : I → Bool) {ψ : QState I}
    (h : Normalized ψ) (n : ℕ) :
    circuit R M ψ n ∈ unitaryGroup (C × I) ℂ := by
  induction n with
  | zero => exact one_mem _
  | succ n ih =>
    rw [circuit]
    split
    · exact (unitaryGroup _ _).mul_mem (step_unitary R _ M h) ih
    · exact ih

/-- The sum of the stopped vectors from earlier steps is untouched. -/
theorem past (R : Record q C) (M : I → Bool) (ψ : QState I) (h : n < q) :
    step R ⟨n,h⟩ M ψ *ᵥ (∑ k ∈ previous q n, pack (R.hit k) (halt M ψ k.val)) =
      ∑ k ∈ previous q n, pack (R.hit k) (halt M ψ k.val) := by
  rw [mulVec_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact stopped R (show k < ⟨n,h⟩ from (Finset.mem_filter.mp hk).2) _ _ _

/-- Exact state invariant, before any measurement, for all prefixes. -/
theorem prefix_state (R : Record q C) (M : I → Bool) (ψ : QState I) (hn : n ≤ q) :
    circuit R M ψ n *ᵥ pack R.start ψ =
      pack R.start (live M ψ n) +
      ∑ k ∈ previous q n, pack (R.hit k) (halt M ψ k.val) := by
  induction n with
  | zero => simp [previous,circuit,live]
  | succ n ih =>
    have h : n < q := hn
    have hm : (⟨n,h⟩ : Fin q) ∉ previous q n := by simp [previous]
    rw [circuit,dite_eq_left h,← mulVec_mulVec,ih h.le,mulVec_add,past,fork,
      next_set h,Finset.sum_insert hm,next_live,add_assoc]
    rfl

/-- The final q-bit unitary state is a disjoint sum of the live vector
and the q first-positive vectors of the measured experiment. -/
theorem history (R : Record q C) (M : I → Bool) (ψ : QState I) :
    circuit R M ψ q *ᵥ pack R.start ψ = pack R.start (live M ψ q) +
      ∑ k : Fin q, pack (R.hit k) (halt M ψ k.val) := by
  rw [prefix_state R M ψ le_rfl]
  have h : previous q q = Finset.univ := Finset.filter_true_of_mem fun k _ => k.isLt
  rw [h]

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
