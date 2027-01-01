/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Seeds

@[expose] public section

/-!
# Recover the original heuristic seed and its output from the search law
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Heuristic

open Filter
open Real (sqrt)
open scoped ENNReal Topology
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]

/-- An observed answer comes from a concrete original seed. In particular a
returned seed is never mistaken for the solution in the output register. -/
theorem returned (F : X → Bool) (G : (X → Bool) → R → X) (k : ℕ)
    (r : Receipt (Fin (Fintype.card R)) X)
    (hr : r ∈ (prefixLaw Fintype.card_pos F (index G) k).support) (x : X)
    (he : r.output = some x) :
    F x = true ∧ ∃ s : R, r.raw.1 = some (Fintype.equivFin R s) ∧ x = G F s := by
  obtain ⟨ho, hx⟩ := correct _ F _ _ _ hr
  refine ⟨hx x he, ?_⟩
  rw [ho] at he
  cases h : r.raw.1 with
  | none => simp [h] at he
  | some i =>
    refine ⟨(Fintype.equivFin R).symm i, by simp, ?_⟩
    simpa only [h, Option.map_some, Option.some.injEq, index] using he.symm

/-- A support input with positive hit probability has a concrete marked
output, regardless of the trials used on other inputs. -/
theorem has_solution (D : PMF (X → Bool)) (G : (X → Bool) → R → X)
    (h : classicalTime Fintype.card_pos D (index G) ≠ ⊤) :
    ∀ F ∈ D.support, ∃ r : R, F (G F r) = true := by
  intro F hf
  obtain ⟨r, hr⟩ := Finset.card_pos.mp ((support_iff D G).mp h F hf)
  exact ⟨r, (Finset.mem_filter.mp hr).2⟩

end Qatlib.Papers.QCounting98.MainResults.Heuristic
