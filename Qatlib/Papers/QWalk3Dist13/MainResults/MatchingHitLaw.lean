/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Hypergeometric sampling of matched collision partners

The sampling step in Lemma 5.5 of Childs, Jeffery, Kothari, and Magniez
([arXiv v1](https://arxiv.org/pdf/1302.7316v1#page=17)) picks a uniform fixed-size
subset of the left population and counts its partners on the right. Disjoint
collision pairs give an exact hypergeometric law. The population size in the
law is the cardinality of the actual left set from which the sample is drawn.
The concentration step of the lemma requires a separate estimate.
-/

open Finset

namespace Qatlib.Papers.QWalk3Dist13

/-- Count samples of the given size containing exactly the specified number of marked elements. -/
theorem card_samples_with_hits {α : Type} [DecidableEq α] (population marked : Finset α)
    (subset : marked ⊆ population) {size hits : ℕ} (possible : hits ≤ size) :
    ((population.powersetCard size).filter (fun sample => (sample ∩ marked).card = hits)).card =
      marked.card.choose hits * (population \ marked).card.choose (size - hits) := by
  let pairs := (marked.powersetCard hits) ×ˢ ((population \ marked).powersetCard (size - hits))
  have recover (a b : Finset α) (ha : a ⊆ marked) (hb : b ⊆ population \ marked) :
      (a ∪ b) ∩ marked = a ∧ (a ∪ b) \ marked = b := by
    have outside : ∀ x ∈ b, x ∉ marked := fun x hx => (mem_sdiff.mp (hb hx)).2
    constructor
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hm⟩
        · exact hx
        · exact (outside x hx hm).elim
      · exact fun hx => ⟨Or.inl hx, ha hx⟩
    · ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hm⟩
        · exact (hm (ha hx)).elim
        · exact hx
      · exact fun hx => ⟨Or.inr hx, outside x hx⟩
  have count : pairs.card =
      ((population.powersetCard size).filter (fun sample => (sample ∩ marked).card = hits)).card := by
    apply card_nbij' (fun p => p.1 ∪ p.2) (fun sample => (sample ∩ marked, sample \ marked))
    · intro p hp
      have left := mem_powersetCard.mp (mem_product.mp hp).1
      have right := mem_powersetCard.mp (mem_product.mp hp).2
      have hd : Disjoint p.1 p.2 := disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp (right.1 hy)).2 (left.1 hx)
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨union_subset (left.1.trans subset)
          (right.1.trans sdiff_subset), ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hd, left.2, right.2]
        omega
      · rw [(recover _ _ left.1 right.1).1, left.2]
    · intro sample hm
      have h := mem_filter.mp hm
      have hs := mem_powersetCard.mp h.1
      apply mem_product.mpr
      refine ⟨mem_powersetCard.mpr ⟨inter_subset_right, h.2⟩,
        mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        have hx' := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hs.1 hx'.1, hx'.2⟩
      · have hc := card_sdiff_add_card_inter sample marked
        rw [h.2, hs.2] at hc
        change (sample \ marked).card = size - hits
        omega
    · intro p hp
      have left := mem_powersetCard.mp (mem_product.mp hp).1
      have right := mem_powersetCard.mp (mem_product.mp hp).2
      exact Prod.ext (recover _ _ left.1 right.1).1 (recover _ _ left.1 right.1).2
    · intro sample _
      exact (union_comm _ _).trans (sdiff_union_inter sample marked)
  rw [← count]
  simp only [pairs, card_product, card_powersetCard]

/-- Right partners discovered by a sample of left endpoints. -/
def matchingHits {α β : Type} [DecidableEq α] [DecidableEq β]
    (matching : Finset (α × β)) (sample : Finset α) : Finset β :=
  (matching.filter (fun p => p.1 ∈ sample)).image Prod.snd

/-- A matching's discovered right partners and its selected left endpoints have the same count. -/
theorem matching_hits_card {α β : Type} [DecidableEq α] [DecidableEq β]
    (matching : Finset (α × β)) (sample : Finset α)
    (left : Set.InjOn Prod.fst (matching : Set (α × β)))
    (right : Set.InjOn Prod.snd (matching : Set (α × β))) :
    (matchingHits matching sample).card = (sample ∩ matching.image Prod.fst).card := by
  let selected := matching.filter fun p => p.1 ∈ sample
  have hleft : Set.InjOn Prod.fst (selected : Set (α × β)) :=
    left.mono (filter_subset _ _)
  have hright : Set.InjOn Prod.snd (selected : Set (α × β)) :=
    right.mono (filter_subset _ _)
  have image_eq : selected.image Prod.fst = sample ∩ matching.image Prod.fst := by
    ext x
    simp only [selected, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
      exact ⟨hs, p, hp, rfl⟩
    · rintro ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨hp, hx⟩, rfl⟩
  change (selected.image Prod.snd).card = _
  rw [card_image_of_injOn hright, ← image_eq, card_image_of_injOn hleft]

/-- The uniform fraction of fixed-size samples discovering exactly the specified number
of partners equals the hypergeometric mass with the actual left population size. -/
theorem matching_hit_fraction {α β : Type} [DecidableEq α] [DecidableEq β]
    (population : Finset α) (matching : Finset (α × β))
    (left : Set.InjOn Prod.fst (matching : Set (α × β)))
    (right : Set.InjOn Prod.snd (matching : Set (α × β)))
    (inside : matching.image Prod.fst ⊆ population) {size hits : ℕ} (possible : hits ≤ size) :
    (((population.powersetCard size).filter
      (fun sample => (matchingHits matching sample).card = hits)).card : ℝ) /
        (population.card.choose size : ℝ) =
      ((matching.card.choose hits * (population.card - matching.card).choose (size - hits) : ℕ) :
        ℝ) / (population.card.choose size : ℝ) := by
  simp_rw [matching_hits_card matching _ left right]
  rw [card_samples_with_hits population _ inside possible, card_sdiff_of_subset inside,
    card_image_of_injOn left]

/-- The exact hit law on all natural hit counts, including impossible counts above the sample
size. The explicit zero branch accounts for truncated subtraction on natural numbers. -/
theorem matching_hit_fraction_total {α β : Type} [DecidableEq α] [DecidableEq β]
    (population : Finset α) (matching : Finset (α × β))
    (left : Set.InjOn Prod.fst (matching : Set (α × β)))
    (right : Set.InjOn Prod.snd (matching : Set (α × β)))
    (inside : matching.image Prod.fst ⊆ population) (size hits : ℕ) :
    (((population.powersetCard size).filter
      (fun sample => (matchingHits matching sample).card = hits)).card : ℝ) /
        (population.card.choose size : ℝ) =
      if hits ≤ size then
        ((matching.card.choose hits * (population.card - matching.card).choose (size - hits) :
          ℕ) : ℝ) / (population.card.choose size : ℝ)
      else 0 := by
  split_ifs with possible
  · exact matching_hit_fraction population matching left right inside possible
  · have noSamples :
        (population.powersetCard size).filter
          (fun sample => (matchingHits matching sample).card = hits) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro sample h
      obtain ⟨sample_mem, hit_count⟩ := mem_filter.mp h
      rw [matching_hits_card matching sample left right] at hit_count
      have bound := card_le_card
        (inter_subset_left : sample ∩ matching.image Prod.fst ⊆ sample)
      rw [hit_count, (mem_powersetCard.mp sample_mem).2] at bound
      exact possible bound
    simp [noSamples]

end Qatlib.Papers.QWalk3Dist13
