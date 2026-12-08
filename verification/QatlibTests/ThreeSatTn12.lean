module

public import Qatlib.Papers.ThreeSatTn12.MainResults.ClauseTensor

/-!
# Separate consumer for the 3SAT clause tensor and projector counterexamples
-/

public section

open scoped BigOperators
open Qatlib.Papers.ThreeSatTn12.MainResults

namespace QatlibTests.ThreeSatTn12

/-- The actual one-clause contraction distinguishes the printed and corrected tables. -/
theorem single_positive_clause :
    (∑ x : Triple, singleClause printedClause x ^ 2) = 1 ∧
      (∑ x : Triple, singleClause allowedClause x ^ 2) = 7 :=
  printed_and_corrected_counts

/-- Equation (5) gives commuting projections with no nonzero common zero-energy state. -/
theorem commuting_not_frustration_free :
    (∀ a b ψ, penalty a (penalty a ψ) = penalty a ψ ∧
      penalty a (penalty b ψ) = penalty b (penalty a ψ)) ∧
      (∀ ψ : Triple → ℂ, (fun x => ∑ a : Triple, penalty a ψ x) = ψ) ∧
      (¬ ∃ ψ : Triple → ℂ, ψ ≠ 0 ∧ ∀ rejected, penalty rejected ψ = 0) :=
  ⟨penalty_idempotent_and_commutes, all_penalties_sum, no_common_zero⟩

end QatlibTests.ThreeSatTn12
