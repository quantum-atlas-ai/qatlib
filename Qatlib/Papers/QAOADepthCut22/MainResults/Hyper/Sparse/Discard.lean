/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Trim
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Bounding the discarded clauses by repeated tuples and degree excesses

No factor of the full degree is paid for a saturated site. This matters
when the sparse mean degree is just below the target regular degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {k D : ℕ}
  (T : E → Fin (k+1) → V)

/-- Labels that have been replaced by private clauses. -/
def discarded (D : ℕ) := Finset.univ.filter fun e => ¬kept T D e

/-- Clauses with a repeated coordinate. -/
def degenerate := Finset.univ.filter fun e => ¬Function.Injective (T e)

/-- Incidences at v rejected by the degree cap. -/
def rejected (D : ℕ) (v : V) :=
  starAt (support T) v \ clip D (starAt (support T) v)

/-- The number of rejected incidences is exactly the positive excess. -/
theorem rejected_card (D : ℕ) (v : V) :
    (rejected T D v).card = (starAt (support T) v).card - (D+1) := by
  rw [rejected,Finset.card_sdiff_of_subset (clip_subset _ _),clip_card]
  omega

variable [Fintype V]

/-- Only repeated-coordinate tuples and locally rejected incidences can
cost a clause. -/
theorem discard_bound (D : ℕ) :
    (discarded T D).card ≤ (degenerate T).card +
      ∑ v, ((starAt (support T) v).card - (D+1)) := by
  have hs : discarded T D ⊆ degenerate T ∪ Finset.univ.biUnion (rejected T D) := by
    intro e he
    by_cases h : Function.Injective (T e)
    · refine Finset.mem_union_right _ ?_
      by_contra h'
      apply (Finset.mem_filter.mp he).2
      refine ⟨h,fun v hv => ?_⟩
      by_contra hn
      exact h' (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨(mem_starAt _).mpr hv,hn⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine ((Finset.card_le_card hs).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left ?_ _)
  simpa only [rejected_card] using Finset.card_biUnion_le
    (s := Finset.univ) (t := rejected T D)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
