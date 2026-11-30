/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

/-!
# Subtuple counts in a uniform loading stage

[BelovsLee2011Distinctness], Lemma 17
([arXiv:1108.3022v1](https://arxiv.org/pdf/1108.3022v1#page=13)).
To see a particular subtuple in a loaded set, the loaded set must contain
the selected members and avoid the other members of their equality class.
The exact counting identity gives the finite expectation used before the
asymptotic estimates in the learning-graph argument.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace Qatlib.Papers.KDistinctness11.MainResults

variable {X : Type*} [DecidableEq X]

/-- Count the `r`-subsets of the ground set whose intersection with the
equality class `B` is exactly the designated subtuple `T`. -/
theorem card_loading_with_subtuple (A B T : Finset X) (r : ℕ)
    (hBA : B ⊆ A) (hTB : T ⊆ B) (hr : T.card ≤ r) :
    ((A.powersetCard r).filter fun S => S ∩ B = T).card =
      (A.card - B.card).choose (r - T.card) := by
  have hrelabel : (A.powersetCard r).filter (fun S => S ∩ B = T) =
      ((A \ (B \ T)).powersetCard r).filter (T ⊆ ·) := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hSA, hcard⟩, hST⟩
      refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro i hi
        apply mem_sdiff.mpr
        refine ⟨hSA hi, ?_⟩
        intro hb
        exact (mem_sdiff.mp hb).2 (hST ▸ mem_inter.mpr ⟨hi, (mem_sdiff.mp hb).1⟩)
      · intro i hi
        rw [← hST] at hi
        exact (mem_inter.mp hi).1
    · rintro ⟨⟨hS, hcard⟩, hTS⟩
      refine ⟨⟨hS.trans sdiff_subset, hcard⟩, Subset.antisymm ?_ ?_⟩
      · intro i hi
        obtain ⟨his, hib⟩ := mem_inter.mp hi
        by_contra hit
        exact (mem_sdiff.mp (hS his)).2 (mem_sdiff.mpr ⟨hib, hit⟩)
      · intro i hi
        exact mem_inter.mpr ⟨hTS hi, hTB hi⟩
  have htarget : T ⊆ A \ (B \ T) := fun i hi =>
    mem_sdiff.mpr ⟨hBA (hTB hi), fun hb => (mem_sdiff.mp hb).2 hi⟩
  rw [hrelabel, card_filter_powersetCard_subset T (A \ (B \ T)) r htarget hr,
    card_sdiff_of_subset (sdiff_subset.trans hBA), card_sdiff_of_subset hTB]
  congr 1
  have hcard := card_le_card hTB
  omega

/-- The exact expected number of a collection of designated `t`-subtuples
under uniform sampling of an `r`-subset, together with positivity of the sample count.
Each family entry names an equality class and a selected subset of it. -/
theorem uniform_subtuple_expectation (A : Finset X) (r t : ℕ)
    (family : Finset (Finset X × Finset X)) (htr : t ≤ r) (hrA : r ≤ A.card)
    (hFamily : ∀ c ∈ family, c.1 ⊆ A ∧ c.2 ⊆ c.1 ∧ c.2.card = t) :
    0 < (A.powersetCard r).card ∧
    ((∑ S ∈ A.powersetCard r, ∑ c ∈ family, if S ∩ c.1 = c.2 then (1 : ℝ) else 0) /
      ((A.powersetCard r).card : ℝ)) =
      (∑ c ∈ family, ((A.card - c.1.card).choose (r - t) : ℝ)) / (A.card.choose r : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [card_powersetCard]
    exact Nat.choose_pos hrA
  rw [card_powersetCard, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨hBA, hTB, hcard⟩ := hFamily c hc
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_loading_with_subtuple A c.1 c.2 r hBA hTB (hcard.symm ▸ htr), hcard]

end Qatlib.Papers.KDistinctness11.MainResults
