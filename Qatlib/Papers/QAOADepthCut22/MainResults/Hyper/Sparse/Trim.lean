/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Saturated
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Ports

@[expose] public section

/-!
# Trimming a tuple input to a bounded-degree uniform hypergraph

The sparse model in reference 31 allows repeated sites within one
clause. Such clauses, and whole clauses rejected by any local degree
cap, get private isolated placeholders. The original clause count does
not change. This operation never queries the random signs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Function

/-- The old vertices and one private isolated block per clause label. -/
abbrev Blocks (V E : Type) (k : ℕ) := V ⊕ E × Fin (k+1)

variable {V E : Type} [DecidableEq V] [Fintype E] {k D : ℕ}
  (T : E → Fin (k+1) → V)

/-- Sites appearing in a tuple, with repetitions suppressed. -/
def support (e : E) := Finset.univ.image (T e)

omit [Fintype E] in
/-- Size before enforcing distinctness is a uniform upper bound. -/
theorem width (e : E) : (support T e).card ≤ k+1 :=
  Finset.card_image_le.trans (by simp)

/-- A deterministic function of one star retaining as many incidences
as possible, up to D+1. -/
def clip (D : ℕ) (S : Finset E) :=
  Classical.choose (Finset.exists_subset_card_eq (min_le_left S.card (D+1)))

omit [Fintype E] in
/-- The selected incidences form a subset of the original star. -/
theorem clip_subset (D : ℕ) (S : Finset E) : clip D S ⊆ S :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (min_le_left S.card (D+1)))).1

omit [Fintype E] in
/-- Exact number of incidences selected at this site. -/
theorem clip_card (D : ℕ) (S : Finset E) : (clip D S).card = min S.card (D+1) :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (min_le_left S.card (D+1)))).2

/-- Retain a tuple if it is injective and every site selects the incidence. -/
def kept (D : ℕ) (e : E) : Prop :=
  Function.Injective (T e) ∧ ∀ v ∈ support T e, e ∈ clip D (starAt (support T) v)

/-- Private replacement sites for a discarded label. -/
def block (e : E) : Fin (k+1) ↪ Blocks V E k :=
  ⟨fun i => .inr (e,i),by intro i j h;simpa using h⟩

open scoped Classical

/-- The bounded-degree instance with a common label set for all inputs. -/
def trim (D : ℕ) (e : E) : Finset (Blocks V E k) :=
  if kept T D e then (support T e).map Embedding.inl
  else Finset.univ.map (block e)

/-- Each output edge has the required number of distinct endpoints. -/
theorem trim_width (D : ℕ) : uniform (trim T D) k := by
  intro e
  unfold trim
  split
  next h =>
    rw [Finset.card_map,support,Finset.card_image_of_injective _ h.1,
      Finset.card_univ,Fintype.card_fin]
  · simp

/-- A real vertex lies on precisely the retained original incidences. -/
theorem real_incidence (e : E) (v : V) :
    Sum.inl v ∈ trim T D e ↔ kept T D e ∧ v ∈ support T e := by
  by_cases h : kept T D e <;> simp [trim,h,Finset.mem_map,block]

/-- Private replacement sites can be incident only on their own label. -/
theorem private_incidence {e f : E} {i : Fin (k+1)}
    (h : Sum.inr (e,i) ∈ trim T D f) : f = e := by
  by_cases he : kept T D f
  · simp [trim,he,Finset.mem_map] at h
  · simpa [trim,he,Finset.mem_map,block] using h

variable [DecidableEq E]

/-- The trimmed instance has degree at most D+1. -/
theorem trim_degree (D : ℕ) : capped (trim T D) D := by
  rintro (v|⟨e,i⟩)
  · have hs : starAt (trim T D) (Sum.inl v) ⊆ clip D (starAt (support T) v) := by
      intro e he
      obtain ⟨h,hv⟩ := (real_incidence T e v).mp ((mem_starAt _).mp he)
      exact h.2 v hv
    exact (Finset.card_le_card hs).trans ((clip_card _ _).trans_le (min_le_right _ _))
  · have hs : starAt (trim T D) (Sum.inr (e,i)) ⊆ {e} :=
      fun f hf => Finset.mem_singleton.mpr (private_incidence T ((mem_starAt _).mp hf))
    exact (Finset.card_le_card hs).trans (by simp)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
