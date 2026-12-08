/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! The candidate edge-query test in [StrelchukSubramanianWesolowski2026], Section 7.1. -/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.BettiHardness26.MainResults

variable {V : Type*} [DecidableEq V]
variable (r : Sym2 V → Sym2 V → Prop) [DecidableRel r] [IsTrans (Sym2 V) r]
  [Std.Antisymm r] [Std.Total r]

/-- A word querying each unordered pair of distinct vertices in a candidate exactly once. -/
def candidateQueryWord (candidate : Finset V) : List (Sym2 V) :=
  (candidate.offDiag.image Sym2.mk.uncurry).sort r

/-- The verification word has the edge-query count printed in Corollary 1. -/
theorem candidate_query_count (candidate : Finset V) :
    (candidateQueryWord r candidate).length = candidate.card.choose 2 := by
  rw [candidateQueryWord, Finset.length_sort, Sym2.card_image_offDiag]

/-- The responses obtained by querying each edge in the explicit verification word. -/
def candidateEdgeAnswers (candidate : Finset V) (edge : Sym2 V → Bool) : List Bool :=
  (candidateQueryWord r candidate).map edge

/-- The verification records one response per scheduled edge query. -/
theorem candidate_answer_count (candidate : Finset V) (edge : Sym2 V → Bool) :
    (candidateEdgeAnswers r candidate edge).length = candidate.card.choose 2 := by
  rw [candidateEdgeAnswers, List.length_map, candidate_query_count]

/-- All oracle responses on this word are true exactly when every
candidate edge is present. -/
theorem candidate_query_correct (candidate : Finset V) (edge : Sym2 V → Bool) :
    (candidateEdgeAnswers r candidate edge).all id = true ↔
      ∀ x ∈ candidate, ∀ y ∈ candidate, x ≠ y → edge (Sym2.mk x y) = true := by
  rw [candidateEdgeAnswers, List.all_map, List.all_eq_true]
  simp only [Function.comp_apply, id_eq]
  constructor
  · intro h x hx y hy hne
    apply h
    rw [candidateQueryWord, Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
  · intro h e he
    rw [candidateQueryWord, Finset.mem_sort] at he
    obtain ⟨⟨x,y⟩, hpair, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hpair
    exact h x hx y hy hne

end Qatlib.Papers.BettiHardness26.MainResults
