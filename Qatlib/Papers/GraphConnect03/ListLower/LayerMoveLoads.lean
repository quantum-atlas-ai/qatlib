/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.MainResults.LowerBounds.GadgetConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Layer moves in the adjacency-list adversary

A move flips one layer's parity and changes both designated forward ports.
For either row in that layer, a changed coordinate is exactly an old or new forward port.
The old-forward query permits both replacement ports to vary. The new-forward query fixes
one of them. These counts give the load product in [DurrMhallaLei2003], Theorem 4.
-/

@[expose] public section

namespace Qatlib.Papers.GraphConnect03.ListLower

open Qatlib.Papers.GraphConnect03.MainResults.LowerBounds
open scoped Classical

/-- Each track replaces its designated forward port with a different label. -/
noncomputable def replacementPorts {p k : ℕ} [NeZero k]
    (ports : ZMod p → Bool → ZMod k) (i : ZMod p) : Finset (ZMod k × ZMod k) :=
  (Finset.univ.erase (ports i false)).product (Finset.univ.erase (ports i true))

/-- All source moves consist of a layer together with a replacement for each track's port. -/
noncomputable def layerMoves {p k : ℕ} [NeZero p] [NeZero k]
    (ports : ZMod p → Bool → ZMod k) : Finset (Σ _ : ZMod p, ZMod k × ZMod k) :=
  Finset.univ.sigma (replacementPorts ports)

/-- There are two independently chosen replacement labels at each layer. -/
theorem layer_moves_card {p k : ℕ} [NeZero p] [NeZero k] (ports : ZMod p → Bool → ZMod k) :
    (layerMoves ports).card = p * (k - 1) ^ 2 := by
  classical
  simp [layerMoves, replacementPorts, Finset.card_sigma, Finset.card_product,
    Finset.card_erase_of_mem, ZMod.card, pow_two]

/-- Select the port for the specified track from a replacement pair. -/
def replacementPort {k : ℕ} (pair : ZMod k × ZMod k) (track : Bool) : ZMod k :=
  if track then pair.2 else pair.1

/-- Apply a layer move to the actual ordered neighbor table. -/
noncomputable def movedNeighbor {p k : ℕ} (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k)
    (move : Σ _ : ZMod p, ZMod k × ZMod k) : GadgetVertex p k → ZMod k → GadgetVertex p k :=
  gadgetNbr (Function.update bits move.1 (!bits move.1))
    (Function.update ports move.1 (replacementPort move.2))


/-- The ordered graph table uniquely determines the forward ports and each layer bit. -/
private theorem gadget_parameters_injective {p k : ℕ}
    {bits bits' : ZMod p → Bool} {ports ports' : ZMod p → Bool → ZMod k}
    (heq : gadgetNbr bits ports = gadgetNbr bits' ports') :
    bits = bits' ∧ ports = ports' := by
  have hports : ports = ports' := by
    funext i track
    have he := congrFun (congrFun heq (Sum.inl (i, track))) (ports i track)
    by_contra h
    simp [gadgetNbr, h] at he
  refine ⟨?_, hports⟩
  funext i
  have h := congrFun (congrFun heq (Sum.inl (i, false))) (ports i false)
  rw [← hports] at h
  simpa [gadgetNbr] using h

/-- The ordered adjacency-list table identifies the moved layer and both new ports. -/
private theorem layer_moves_injective {p k : ℕ}
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k) :
    Function.Injective (movedNeighbor bits ports) := by
  intro m m' h
  obtain ⟨hb, hp⟩ := gadget_parameters_injective h
  have hl : m.1 = m'.1 := by
    by_contra hne
    have he := congrFun hb m.1
    rw [Function.update_self, Function.update_of_ne hne] at he
    cases hbit : bits m.1 <;> simp [hbit] at he
  rcases m with ⟨i, a, b⟩
  rcases m' with ⟨i', a', b'⟩
  change i = i' at hl
  subst i'
  have he := congrFun hp i
  simp only [Function.update_self] at he
  have ha := congrFun he false
  have hbb := congrFun he true
  change a = a' at ha
  change b = b' at hbb
  subst a'
  subst b'
  rfl

/-- Every enumerated move gives a distinct adjacency-list input. -/
theorem distinct_layer_neighbors_card {p k : ℕ} [NeZero p] [NeZero k]
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k) :
    ((layerMoves ports).image (movedNeighbor bits ports)).card = p * (k - 1) ^ 2 := by
  classical
  rw [Finset.card_image_of_injective _ (layer_moves_injective bits ports), layer_moves_card]

/-- A layer move changes a two-track row exactly at its old and new forward ports. -/
theorem moved_neighbor_ne_iff {p k : ℕ} [NeZero p] [NeZero k]
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k)
    (move : Σ _ : ZMod p, ZMod k × ZMod k) (hm : move ∈ layerMoves ports)
    (i : ZMod p) (track : Bool) (q : ZMod k) :
    movedNeighbor bits ports move (.inl (i, track)) q ≠ gadgetNbr bits ports (.inl (i, track)) q ↔
      i = move.1 ∧ (q = ports i track ∨ q = replacementPort move.2 track) := by
  classical
  have hpair := (Finset.mem_sigma.mp hm).2
  have hports := Finset.mem_product.mp hpair
  by_cases hi : i = move.1
  · subst i
    have hnew : replacementPort move.2 track ≠ ports move.1 track := by
      cases track
      · exact (Finset.mem_erase.mp hports.1).1
      · exact (Finset.mem_erase.mp hports.2).1
    by_cases h1 : q = ports move.1 track
    · simp [movedNeighbor, gadgetNbr, h1, Ne.symm hnew]
    · by_cases h2 : q = replacementPort move.2 track
      · simp [movedNeighbor, gadgetNbr, h2, hnew]
      · simp [movedNeighbor, gadgetNbr, h1, h2]
  · simp [movedNeighbor, gadgetNbr, hi]

/-- Clique rows stay unchanged under every layer move. -/
theorem moved_neighbor_clique {p k : ℕ} (bits : ZMod p → Bool)
    (ports : ZMod p → Bool → ZMod k) (move : Σ _ : ZMod p, ZMod k × ZMod k)
    (i q : ZMod k) :
    movedNeighbor bits ports move (.inr i) q = gadgetNbr bits ports (.inr i) q := rfl

/-- The coordinate load counts replacement moves whose neighbor differs from the initial table. -/
noncomputable def layerMoveLoad {p k : ℕ} [NeZero p] [NeZero k]
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k)
    (i : ZMod p) (track : Bool) (q : ZMod k) : ℕ :=
  ((layerMoves ports).filter fun move =>
    movedNeighbor bits ports move (.inl (i, track)) q ≠ gadgetNbr bits ports (.inl (i, track)) q).card

/-- An old-forward coordinate changes under every move at its layer. A backward coordinate
changes only when it becomes the next forward port. -/
theorem layer_move_load_eq {p k : ℕ} [NeZero p] [NeZero k]
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k)
    (i : ZMod p) (track : Bool) (q : ZMod k) :
    layerMoveLoad bits ports i track q =
      if q = ports i track then (k - 1) ^ 2 else k - 1 := by
  classical
  let E : Finset (ZMod k × ZMod k) := if q = ports i track then replacementPorts ports i
    else if track then (Finset.univ.erase (ports i false)).product {q}
    else ({q} : Finset (ZMod k)).product (Finset.univ.erase (ports i true))
  have hset :
      (layerMoves ports).filter (fun move =>
        movedNeighbor bits ports move (.inl (i, track)) q ≠ gadgetNbr bits ports (.inl (i, track)) q)
      = ({i} : Finset (ZMod p)).sigma (fun _ => E) := by
    ext move
    rcases move with ⟨l, a, b⟩
    constructor
    · intro hm
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hm
      obtain ⟨rfl, hq⟩ := (moved_neighbor_ne_iff bits ports _ hmem i track q).mp hne
      have hp := (Finset.mem_sigma.mp hmem).2
      have hp' := Finset.mem_product.mp hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_singleton_self _, ?_⟩
      by_cases he : q = ports i track
      · simpa [E, he] using hp
      · have hr := hq.resolve_left he
        cases track
        · simp only [E, ite_eq_right he]
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hr.symm, hp'.2⟩
        · simp only [E, ite_eq_right he]
          exact Finset.mem_product.mpr ⟨hp'.1, Finset.mem_singleton.mpr hr.symm⟩
    · intro hm
      have hp := Finset.mem_sigma.mp hm
      have hl : l = i := Finset.mem_singleton.mp hp.1
      have hE := hp.2
      subst l
      have heq : (a, b) ∈ replacementPorts ports i ∧
          (q = ports i track ∨ q = replacementPort (a, b) track) := by
        by_cases he : q = ports i track
        · exact ⟨by simpa [E, he] using hE, Or.inl he⟩
        · cases track
          · have hs : (a, b) ∈ ({q} : Finset (ZMod k)).product
                (Finset.univ.erase (ports i true)) := by simpa [E, he] using hE
            obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hs
            have ha := Finset.mem_singleton.mp h₁
            exact ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ha ▸ he, Finset.mem_univ _⟩, h₂⟩,
              Or.inr ha.symm⟩
          · have hs : (a, b) ∈ (Finset.univ.erase (ports i false)).product
                ({q} : Finset (ZMod k)) := by simpa [E, he] using hE
            obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hs
            have hb := Finset.mem_singleton.mp h₂
            exact ⟨Finset.mem_product.mpr ⟨h₁, Finset.mem_erase.mpr ⟨hb ▸ he, Finset.mem_univ _⟩⟩,
              Or.inr hb.symm⟩
      have hmem : ⟨i, a, b⟩ ∈ layerMoves ports :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, heq.1⟩
      exact Finset.mem_filter.mpr ⟨hmem,
        (moved_neighbor_ne_iff bits ports _ hmem i track q).mpr ⟨rfl, heq.2⟩⟩
  rw [layerMoveLoad, hset, Finset.card_sigma]
  simp only [Finset.sum_singleton]
  by_cases he : q = ports i track
  · simp [E, he, replacementPorts, Finset.card_product, Finset.card_erase_of_mem, ZMod.card, pow_two]
  · cases track <;> simp [E, he, Finset.card_erase_of_mem, ZMod.card]

/-- At a coordinate changed by a related layer move, the two directional move loads multiply
to `(k - 1)^3`. This count applies to the finite alphabet of vertex labels itself. -/
theorem layer_move_changed_load_product {p k : ℕ} [NeZero p] [NeZero k]
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k)
    (move : Σ _ : ZMod p, ZMod k × ZMod k) (hm : move ∈ layerMoves ports)
    (i : ZMod p) (track : Bool) (q : ZMod k)
    (hne : movedNeighbor bits ports move (.inl (i, track)) q ≠ gadgetNbr bits ports (.inl (i, track)) q) :
    layerMoveLoad bits ports i track q *
      layerMoveLoad (Function.update bits move.1 (!bits move.1))
        (Function.update ports move.1 (replacementPort move.2)) i track q = (k - 1) ^ 3 := by
  classical
  obtain ⟨rfl, hq⟩ := (moved_neighbor_ne_iff bits ports move hm i track q).mp hne
  have hports := Finset.mem_product.mp (Finset.mem_sigma.mp hm).2
  have hnew : replacementPort move.2 track ≠ ports move.1 track := by
    cases track
    · exact (Finset.mem_erase.mp hports.1).1
    · exact (Finset.mem_erase.mp hports.2).1
  rw [layer_move_load_eq, layer_move_load_eq, Function.update_self]
  rcases hq with h | h
  · have h' : q ≠ replacementPort move.2 track := fun h' => hnew (h'.symm.trans h)
    rw [ite_eq_left h, ite_eq_right h']
    ring
  · have h' : q ≠ ports move.1 track := h.trans_ne hnew
    rw [ite_eq_right h', ite_eq_left h]
    ring


/-- Counting changed moves is equivalent to counting distinct related neighbor tables. -/
theorem layer_move_load_eq_distinct_neighbors {p k : ℕ} [NeZero p] [NeZero k]
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k)
    (i : ZMod p) (track : Bool) (q : ZMod k) :
    (((layerMoves ports).image (movedNeighbor bits ports)).filter (fun nbr =>
      nbr (.inl (i, track)) q ≠ gadgetNbr bits ports (.inl (i, track)) q)).card =
      layerMoveLoad bits ports i track q := by
  classical
  rw [layerMoveLoad, Finset.filter_image]
  exact Finset.card_image_of_injective _ (layer_moves_injective bits ports)


/-- Flipping the single layer bit reverses the parity of the source gadget. -/
theorem parity_of_layer_flip {p : ℕ} [NeZero p] (bits : ZMod p → Bool) (i : ZMod p) :
    parityOf (Function.update bits i (!bits i)) = !parityOf bits := by
  classical
  let other := Finset.univ.filter (fun j : ZMod p => j ≠ i ∧ bits j = true)
  have hi : i ∉ other := by simp [other]
  have hb : Finset.univ.filter (fun j => bits j = true) =
      if bits i then insert i other else other := by
    ext j
    by_cases h : j = i
    · subst j
      cases hs : bits i <;> simp [hs, hi]
    · cases bits i <;> simp [other, h]
  have hu : Finset.univ.filter (fun j => Function.update bits i (!bits i) j = true) =
      if bits i then other else insert i other := by
    ext j
    by_cases h : j = i
    · subst j
      cases bits i <;> simp [hi]
    · cases bits i <;> simp [other, h]
  unfold parityOf
  rw [hb, hu]
  cases bits i <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Finset.card_insert_of_notMem hi,
      Nat.odd_add_one, decide_not, Bool.not_not]

/-- Every move crosses the strong-connectivity promise classes when the clique has at least
two vertices. -/
theorem layer_move_reverses_connectivity {p k : ℕ} [NeZero p] [NeZero k] (hk : 1 < k)
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k)
    (move : Σ _ : ZMod p, ZMod k × ZMod k) :
    (∀ u v : GadgetVertex p k,
      gadgetReach (Function.update bits move.1 (!bits move.1))
        (Function.update ports move.1 (replacementPort move.2)) u v) ↔
      ¬ (∀ u v : GadgetVertex p k, gadgetReach bits ports u v) := by
  rw [gadget_strong_iff _ hk, gadget_strong_iff _ hk, parity_of_layer_flip]
  cases parityOf bits <;> decide


/-- The source relation is reversible. Moving both forward ports back and flipping the same
layer returns the original ordered table. -/
theorem layer_move_inverse {p k : ℕ} [NeZero p] [NeZero k]
    (bits : ZMod p → Bool) (ports : ZMod p → Bool → ZMod k)
    (move : Σ _ : ZMod p, ZMod k × ZMod k) (hm : move ∈ layerMoves ports) :
    let nextBits := Function.update bits move.1 (!bits move.1)
    let nextPorts := Function.update ports move.1 (replacementPort move.2)
    ∃ reverse ∈ layerMoves nextPorts,
      movedNeighbor nextBits nextPorts reverse = gadgetNbr bits ports := by
  classical
  let i := move.1
  let nextBits := Function.update bits i (!bits i)
  let nextPorts := Function.update ports i (replacementPort move.2)
  let reverse : Σ _ : ZMod p, ZMod k × ZMod k := ⟨i, ports i false, ports i true⟩
  have hports := Finset.mem_product.mp (Finset.mem_sigma.mp hm).2
  have hf := (Finset.mem_erase.mp hports.1).1
  have ht := (Finset.mem_erase.mp hports.2).1
  have hr : reverse ∈ layerMoves nextPorts := by
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_product.mpr ?_⟩
    change _ ∈ Finset.univ.erase (nextPorts i false) ∧
      _ ∈ Finset.univ.erase (nextPorts i true)
    simp [reverse, nextPorts, i, replacementPort, Ne.symm hf, Ne.symm ht]
  refine ⟨reverse, hr, ?_⟩
  have hb : Function.update nextBits i (!nextBits i) = bits := by
    funext j
    by_cases h : j = i <;> simp [nextBits, h]
  have hp : Function.update nextPorts i (replacementPort reverse.2) = ports := by
    funext j track
    by_cases h : j = i
    · cases track <;> simp [nextPorts, reverse, replacementPort, h]
    · simp [nextPorts, h]
  change gadgetNbr (Function.update nextBits i (!nextBits i))
    (Function.update nextPorts i (replacementPort reverse.2)) = _
  rw [hb, hp]

end Qatlib.Papers.GraphConnect03.ListLower
