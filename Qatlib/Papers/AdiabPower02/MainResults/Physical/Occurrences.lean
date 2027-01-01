/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Decoder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A query algorithm for indexed constraints including repetitions

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
variable {n m : ℕ}

namespace Queries

open Theorem2

/-- Count failed tests by position, so repeated constraints each contribute. -/
def violations (p : Fin m → Finset (Fin n) → Bool) (I : Finset (Fin n)) : ℤ :=
  ∑ j, if p j I then (0 : ℤ) else 1

/-- Vanishing cost is equivalent to satisfying every indexed test. -/
theorem no_violations (p : Fin m → Finset (Fin n) → Bool) (I : Finset (Fin n)) :
    violations p I = 0 ↔ ∀ j, p j I = true := by
  unfold violations
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intros; split <;> norm_num)]
  simp

/-- If each test reads at most three variables, no higher degree can occur. -/
theorem local_degree (p : Fin m → Finset (Fin n) → Bool) (A : Fin m → Finset (Fin n))
    (ha : ∀ j, (A j).card ≤ 3) (hp : ∀ j I, p j I = p j (I ∩ A j))
    (S : Finset (Fin n)) (hs : 4 ≤ S.card) :
    mobius (violations p) S = 0 := by
  unfold violations
  rw [mobius_sum Finset.univ (fun j I => if p j I then (0 : ℤ) else 1)]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine mobius_eq_zero_of_local _ (A j) (ha j) ?_ S hs
  intro I
  exact congrArg (fun b : Bool => if b then (0 : ℤ) else 1) (hp j I)

/-- A single transcript decides any such indexed family and recovers all costs. -/
theorem instances (p : Fin m → Finset (Fin n) → Bool) (A : Fin m → Finset (Fin n))
    (ha : ∀ j, (A j).card ≤ 3) (hp : ∀ j I, p j I = p j (I ∩ A j)) :
    let t := ask (violations p) (schedule n)
    t.length = 1 + n + n.choose 2 + n.choose 3 ∧
    (∀ I, recover t I = violations p I) ∧
    (accepts t = true ↔ ∃ I, ∀ j, p j I = true) := by
  have h := local_degree p A ha hp
  exact ⟨calls _, decoder h, (accepted h).trans (exists_congr (no_violations p))⟩

/-- The indexed 3CNF version allows repeated clauses and clauses of size zero, one or two. -/
theorem repeated (Φ : Fin m → Finset (Literal n)) (hΦ : ∀ j, (Φ j).card ≤ 3) :
    let t := ask (violations (fun j => clauseSat (Φ j))) (schedule n)
    t.length = 1 + n + n.choose 2 + n.choose 3 ∧
    (∀ I, recover t I = violations (fun j => clauseSat (Φ j)) I) ∧
    (accepts t = true ↔ ∃ I, ∀ j, clauseSat (Φ j) I = true) := by
  refine instances (fun j => clauseSat (Φ j)) (fun j => clauseVars (Φ j)) ?_ ?_
  · exact fun j => Finset.card_image_le.trans (hΦ j)
  · exact fun j I => clauseSat_inter_vars (Φ j) I

/-- Exactly one of the selected variables must lie in each hyperedge. -/
def covers (A : Fin m → Finset (Fin n)) (j : Fin m) (I : Finset (Fin n)) : Bool :=
  decide ((I ∩ A j).card = 1)

/-- The Exact Cover extension uses the same nonadaptive calls with the violation-count oracle. -/
theorem exact_cover (A : Fin m → Finset (Fin n)) (ha : ∀ j, (A j).card ≤ 3) :
    let t := ask (violations (covers A)) (schedule n)
    t.length = 1 + n + n.choose 2 + n.choose 3 ∧
    (∀ I, recover t I = violations (covers A) I) ∧
    (accepts t = true ↔ ∃ I, ∀ j, (I ∩ A j).card = 1) := by
  have h := instances (covers A) A ha (by intro j I; simp [covers, Finset.inter_assoc])
  simpa only [covers, decide_eq_true_eq] using h

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
