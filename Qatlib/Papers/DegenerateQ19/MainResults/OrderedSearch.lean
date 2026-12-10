/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.GreedyPivots
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

/-!
# The restricted candidate search of syndrome OSD-w

[DegenerateQ19], Algorithm 1, varies only the first `w` information
coordinates in increasing reliability order. It decodes every such
assignment to the prescribed syndrome and picks a minimum-weight
candidate for the supplied weight function.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R : Type*} [Fintype I] [DecidableEq I]

/-- The first information positions in the supplied reliability order. -/
def testedCoordinates (order : List I) (pivots : Finset I) (w : ℕ) : Finset I :=
  ((order.filter fun i => i ∉ pivots).take w).toFinset

omit [Fintype I] in
/-- Every position selected for the search is outside the pivot set. -/
theorem tested_coordinates_free (order : List I) (pivots : Finset I) (w : ℕ) (i : I)
    (hi : i ∈ testedCoordinates order pivots w) : i ∉ pivots := by
  have ht := List.mem_toFinset.mp hi
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take ht)).2

/-- Vary the tested coordinates and keep the hard decisions elsewhere. -/
def assignTested (tested : Finset I) (hard : Bits I) (a : Bits tested) : Bits I :=
  fun i => if hi : i ∈ tested then a ⟨i, hi⟩ else hard i

/-- Encode a tried assignment using the actual pivot set from the greedy scan. -/
noncomputable def osdCandidate (H : Matrix R I (ZMod 2)) (order : List I)
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (w : ℕ) (hard : Bits I) (a : Bits (testedCoordinates order (greedyPivots H order ∅) w)) :
    Bits I :=
  let pivots := greedyPivots H order ∅
  syndromeEncode H pivots (greedy_pivots_basis H order horder) s hs (assignTested _ hard a)

/-- Each candidate has the prescribed syndrome and realizes the chosen
values throughout the information register. -/
theorem osd_candidate_spec (H : Matrix R I (ZMod 2)) (order : List I)
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (w : ℕ) (hard : Bits I) (a : Bits (testedCoordinates order (greedyPivots H order ∅) w)) :
    H.mulVec (osdCandidate H order horder s hs w hard a) = s ∧
      ∀ i, i ∉ greedyPivots H order ∅ →
        osdCandidate H order horder s hs w hard a i =
          assignTested (testedCoordinates order (greedyPivots H order ∅) w) hard a i := by
  apply (syndrome_encode_iff H _ (greedy_pivots_basis H order horder) s hs _ _).mpr
  rfl

/-- Different assignments never collapse to the same decoded candidate. -/
theorem osd_candidate_injective (H : Matrix R I (ZMod 2)) (order : List I)
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (w : ℕ) (hard : Bits I) : Function.Injective (osdCandidate H order horder s hs w hard) := by
  intro a b hab
  funext i
  have hfree := tested_coordinates_free order (greedyPivots H order ∅) w i.1 i.2
  have ha := (osd_candidate_spec H order horder s hs w hard a).2 i.1 hfree
  have hb := (osd_candidate_spec H order horder s hs w hard b).2 i.1 hfree
  rw [hab, hb] at ha
  simpa only [assignTested, dite_eq_left i.2] using ha.symm

/-- The search enumerates one candidate per binary assignment of the
tested information positions. -/
theorem osd_candidate_count (H : Matrix R I (ZMod 2)) (order : List I)
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (w : ℕ) (hard : Bits I) :
    Fintype.card (Set.range (osdCandidate H order horder s hs w hard)) =
      2 ^ (testedCoordinates order (greedyPivots H order ∅) w).card := by
  rw [← Fintype.card_congr (Equiv.ofInjective _ (osd_candidate_injective H order horder s hs w hard))]
  simp [Bits, ZMod.card]

/-- The source's finite search selects an assignment whose decoded weight
is smallest among all tested candidates. -/
theorem osd_minimum_exists (H : Matrix R I (ZMod 2)) (order : List I)
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (w : ℕ) (hard : Bits I) (weight : Bits I → ℕ) :
    ∃ a, ∀ b, weight (osdCandidate H order horder s hs w hard a) ≤
      weight (osdCandidate H order horder s hs w hard b) := by
  let candidates := Finset.univ (α := Bits (testedCoordinates order (greedyPivots H order ∅) w))
  obtain ⟨a, _, ha⟩ := candidates.exists_min_image
    (weight ∘ osdCandidate H order horder s hs w hard) ⟨0, Finset.mem_univ _⟩
  exact ⟨a, fun b => ha b (Finset.mem_univ _)⟩

/-- Decode at the minimizing assignment from the finite OSD-w search. -/
noncomputable def orderedSyndromeDecode (H : Matrix R I (ZMod 2)) (order : List I)
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (w : ℕ) (hard : Bits I) (weight : Bits I → ℕ) : Bits I :=
  osdCandidate H order horder s hs w hard
    (Classical.choose (osd_minimum_exists H order horder s hs w hard weight))

/-- OSD-w returns a vector of the requested syndrome with weight at most
that of each candidate tested at the selected information positions. -/
theorem ordered_syndrome_decode_spec (H : Matrix R I (ZMod 2)) (order : List I)
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (w : ℕ) (hard : Bits I) (weight : Bits I → ℕ) :
    H.mulVec (orderedSyndromeDecode H order horder s hs w hard weight) = s ∧
      ∀ a, weight (orderedSyndromeDecode H order horder s hs w hard weight) ≤
        weight (osdCandidate H order horder s hs w hard a) := by
  unfold orderedSyndromeDecode
  exact ⟨(osd_candidate_spec H order horder s hs w hard _).1,
    Classical.choose_spec (osd_minimum_exists H order horder s hs w hard weight)⟩

end Qatlib.Papers.DegenerateQ19.MainResults
