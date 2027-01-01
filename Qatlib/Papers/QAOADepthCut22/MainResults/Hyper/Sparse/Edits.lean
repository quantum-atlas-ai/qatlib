/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Ports
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One layer amplifies the number of changed labels by a fixed factor

Only ports attached to old sites touched by changed edges can need
new incidences. The factor is independent of the register size.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Function Sum

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {k D : ℕ} {H A : E → Finset V} {J B : E → Bool}

/-- All old signs are preserved and every auxiliary edge has sign false. -/
def extendSign (J : E → Bool) : Labels E V D → Bool
  | inl e => J e
  | inr _ => false

/-- A specified finite set contains all edits to the signed instance. -/
def edited (H A : E → Finset V) (J B : E → Bool) (C : Finset E) : Prop :=
  ∀ e ∉ C, H e = A e ∧ J e = B e

/-- All sites potentially affected by one edit. -/
def touched (H A : E → Finset V) (C : Finset E) := C.biUnion H ∪ C.biUnion A

omit [Fintype E] [DecidableEq E] in
/-- A uniform bound for the number of sites touched. -/
theorem touched_card (hu : uniform H k) (ha : uniform A k) (C : Finset E) :
    (touched H A C).card ≤ 2 * (C.card * (k+1)) := by
  rw [touched,two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => (hu e).le)
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => (ha e).le))

omit [DecidableEq E] in
/-- The star at an untouched site is identical in the two inputs. -/
theorem star_same {C : Finset E} (h : edited H A J B C) {v : V} (hv : v ∉ touched H A C) :
    starAt H v = starAt A v := by
  ext e
  rw [mem_starAt,mem_starAt]
  by_cases he : e ∈ C
  · exact ⟨fun h' => (hv (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,he,h'⟩))).elim,
      fun h' => (hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,h'⟩))).elim⟩
  · rw [(h e he).1]

/-- The multiplicative cost of one sparse padding step. -/
def factor (k D : ℕ) := 1+2*(k+1)*(D+1)

/-- A small edit of the old instance remains a small edit of the enlarged one. -/
theorem edit_attach (D : ℕ) (hu : uniform H k) (ha : uniform A k) {C : Finset E}
    (h : edited H A J B C) :
    ∃ G : Finset (Labels E V D), G.card ≤ C.card * factor k D ∧
      edited (attach H k D) (attach A k D) (extendSign J) (extendSign B) G := by
  let slots := (touched H A C) ×ˢ (Finset.univ : Finset (Fin (D+1)))
  refine ⟨C.map Embedding.inl ∪ slots.map Embedding.inr,?_,?_⟩
  · apply (Finset.card_union_le _ _).trans
    rw [Finset.card_map,Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_fin]
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ (touched_card hu ha C)) _).trans ?_
    unfold factor
    exact le_of_eq (by ring)
  · rintro (e|⟨v,i⟩) he
    · have hn : e ∉ C := fun hm =>
        he (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e,hm,rfl⟩))
      exact ⟨congrArg (Finset.map Embedding.inl) (h e hn).1,(h e hn).2⟩
    · have hn : v ∉ touched H A C := fun hm =>
        he (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(v,i),
          Finset.mem_product.mpr ⟨hm,Finset.mem_univ _⟩,rfl⟩))
      refine ⟨?_,rfl⟩
      simp only [attach,mount,vacant,star_same h hn]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
