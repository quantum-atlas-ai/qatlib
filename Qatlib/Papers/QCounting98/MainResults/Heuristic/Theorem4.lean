/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Unit
public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Output

@[expose] public section

/-!
# Theorem 4 for an arbitrary finite seed type and input distribution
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

/-- Count each preparation, inverse, phase evaluation, check and heuristic
access separately, including the final computation of the reported output.
A distribution on a proper family is represented by zero weight off that family. -/
theorem theorem4 (D : PMF (X → Bool)) (G : (X → Bool) → R → X)
    (T : ℝ) (hT : classicalTime Fintype.card_pos D (index G) ≤ ENNReal.ofReal T) :
    (∀ F ∈ D.support, 0 < (goodSeeds F G).card) ∧
    Tendsto (pending Fintype.card_pos D (index G)) atTop (𝓝 0) ∧
    (∀ F k r, r ∈ (prefixLaw Fintype.card_pos F (index G) k).support →
      ∀ x, r.output = some x →
        F x = true ∧ ∃ s : R, r.raw.1 = some (Fintype.equivFin R s) ∧ x = G F s) ∧
    quantumTime Fintype.card_pos D (index G) unitPrices ≤ ENNReal.ofReal (2406 * sqrt T) := by
  obtain ⟨ht, _, hu⟩ := theorem6 _ D (index G) unitPrices T hT
  refine ⟨(support_iff D G).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT),
    ht, fun F k r hr => returned F G k r hr, ?_⟩
  rw [show 401 * (priceSum unitPrices : ℝ) = 2406 by norm_num [unitPrices, priceSum]] at hu
  exact hu

end Qatlib.Papers.QCounting98.MainResults.Heuristic
