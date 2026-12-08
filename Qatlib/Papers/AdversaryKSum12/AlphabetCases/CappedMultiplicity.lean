/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversaryKSum12.ArrayWitness.SourceModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Multiplicities sufficient for a small-alphabet search

In [BelovsSpalek2012], §1, the search for occurrences of each group element stops
after finding `k` indices of that value. The resulting capped multiplicities
determine the original decision predicate, with no assumption on the input distribution.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.AdversaryKSum12.AlphabetCases

open Qatlib.Papers.AdversaryKSum12.ArrayWitness

/-- Deciding a `k`-sum only requires the multiplicity of each symbol capped at `k`.
A feasible tuple of counts lifts to an actual subset of distinct input indices. -/
theorem kSum_iff_capped_counts {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n k : ℕ} (x : Fin n → G) (t : G) :
    KSumProblem t k x ↔ ∃ c : G → ℕ, (∑ g, c g) = k ∧ (∑ g, c g • g) = t ∧
      ∀ g, c g ≤ min k ((Finset.univ.filter fun i => x i = g).card) := by
  classical
  constructor
  · rintro ⟨s, hcard, hsum⟩
    let c := fun g : G => (s.filter fun i => x i = g).card
    refine ⟨c, ?_, ?_, ?_⟩
    · simpa [c, hcard] using Finset.sum_card_fiberwise_eq_card_filter s Finset.univ x
    · simpa [c, Finset.sum_const, hsum] using Finset.sum_fiberwise' s x id
    · intro g
      apply le_min
      · exact (Finset.card_filter_le _ _).trans hcard.le
      · apply Finset.card_le_card
        exact Finset.filter_subset_filter _ (Finset.subset_univ s)
  · rintro ⟨c, hcard, hsum, hcap⟩
    choose parts hsub hsize using fun g => Finset.exists_subset_card_eq
      ((hcap g).trans (min_le_right _ _))
    have hval (g : G) {i : Fin n} (hi : i ∈ parts g) : x i = g :=
      (Finset.mem_filter.mp (hsub g hi)).2
    have hdisj : ((Finset.univ : Finset G) : Set G).PairwiseDisjoint parts := by
      intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun i ha hb => hab ((hval a ha).symm.trans (hval b hb))
    refine ⟨Finset.univ.biUnion parts, ?_, ?_⟩
    · rw [Finset.card_biUnion hdisj]; simpa only [hsize] using hcard
    · rw [Finset.sum_biUnion hdisj, ← hsum]
      apply Finset.sum_congr rfl
      intro g _
      calc
        ∑ i ∈ parts g, x i = ∑ _i ∈ parts g, g :=
          Finset.sum_congr rfl (fun _ hi => hval g hi)
        _ = _ := by rw [Finset.sum_const, hsize]

end Qatlib.Papers.AdversaryKSum12.AlphabetCases
