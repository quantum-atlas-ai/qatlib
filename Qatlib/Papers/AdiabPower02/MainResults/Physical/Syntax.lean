/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Transcript
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The violation function does not specify the input 3CNF

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults


namespace Queries

open Theorem2

/-- Two opposite occurrences of the last literal with the first two literals fixed. -/
def pair (z : Fin 4) : Finset (Finset (Literal 4)) :=
  {{(0, true), (1, true), (z, true)}, {(0, true), (1, true), (z, false)}}

/-- Each witness uses two distinct three-literal clauses on three distinct variables. -/
theorem pair_shape :
    pair 2 ≠ pair 3 ∧ ∀ Φ ∈ ({pair 2, pair 3} : Finset (Finset (Finset (Literal 4)))),
      Φ.card = 2 ∧ ∀ c ∈ Φ, c.card = 3 ∧ (clauseVars c).card = 3 := by
  decide +kernel

/-- The two choices of the third variable have identical costs on all sixteen inputs. -/
theorem same_cost : unsatCount (pair 2) = unsatCount (pair 3) := by
  have h : ∀ I ∈ (Finset.univ : Finset (Fin 4)).powerset,
      unsatCount (pair 2) I = unsatCount (pair 3) I := by
    decide +kernel
  exact funext fun I => h I (by simp)

/-- Even an inverse with access to every value cannot recover the exact set of clauses. -/
theorem no_inverse (R : (Finset (Fin 4) → ℤ) → Finset (Finset (Literal 4))) :
    ∃ Φ : Finset (Finset (Literal 4)), Φ.card = 2 ∧
      (∀ c ∈ Φ, c.card = 3 ∧ (clauseVars c).card = 3) ∧ R (unsatCount Φ) ≠ Φ := by
  obtain ⟨hne, h⟩ := pair_shape
  by_cases e : R (unsatCount (pair 2)) = pair 2
  · have q := h (pair 3) (by simp)
    refine ⟨pair 3, q.1, q.2, ?_⟩
    rw [← same_cost, e]
    exact hne
  have q := h (pair 2) (by simp)
  exact ⟨pair 2, q.1, q.2, e⟩

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
