/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProbStructure26.StatePrep.Dicke

/-!
# Control isolation for packed Dicke representatives

[Jiang2026ProblemStructure], Lemma S2 specifies the controls next to the two
sites of an excitation transfer. Each child is right-packed. The neighboring
bits identify its boundary up to the value at the transfer site. We prove
that the shared control assignment and the two allowed support patterns
select exactly the intended two representatives, across all valid child
weights. The result concerns basis patterns and control counts on the
occupied subspace, leaving gate synthesis and scheduling separate.

[arXiv](https://arxiv.org/abs/2609.40105v1)
-/

@[expose] public section

namespace Qatlib.Papers.ProbStructure26.StatePrep

open Qatlib.Papers.ProbStructure26.StatePrep (packed)

/-- The neighbors of a transfer site strictly inside its own child register. -/
def packedBoundaryControls {m : ℕ} (site : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i => i.val + 1 = site.val ∨ i.val = site.val + 1

/-- The control predicate requires a zero to the left and a one to the right
of the transfer site, for each of those neighbors present in the child. -/
def PackedBoundaryMatch {m : ℕ} (site : Fin m) (x : Fin m → Bool) : Prop :=
  ∀ i ∈ packedBoundaryControls site, x i = decide (site.val < i.val)

/-- A packed child satisfies the boundary controls exactly when its cut is
at the transfer site or immediately after it. -/
theorem packed_boundary_match_iff {m w : ℕ} (site : Fin m) (hw : w ≤ m) :
    PackedBoundaryMatch site (packed m w) ↔
      w = m - site.val - 1 ∨ w = m - site.val := by
  constructor
  · intro hmatch
    have upper : w ≤ m - site.val := by
      by_cases h : site.val = 0
      · simpa [h] using hw
      let i : Fin m := ⟨site.val - 1, by have := site.isLt; omega⟩
      have hmem : i ∈ packedBoundaryControls site := by
        simp only [packedBoundaryControls, Finset.mem_filter, Finset.mem_univ, true_and]
        left
        dsimp [i]
        omega
      have hbit := hmatch i hmem
      have hlt : ¬ site.val < i.val := by dsimp [i]; omega
      simp only [packed, hlt, decide_false, decide_eq_false_iff_not] at hbit
      dsimp [i] at hbit
      omega
    have lower : m - site.val - 1 ≤ w := by
      by_cases h : site.val + 1 < m
      · let i : Fin m := ⟨site.val + 1, h⟩
        have hmem : i ∈ packedBoundaryControls site := by simp [packedBoundaryControls, i]
        have hbit := hmatch i hmem
        have hlt : site.val < i.val := by dsimp [i]; omega
        simp only [packed, hlt, decide_true, decide_eq_true_eq] at hbit
        dsimp [i] at hbit
        omega
      · have := site.isLt
        omega
    omega
  · intro hw' i hi
    simp only [packedBoundaryControls, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlt := site.isLt
    simp only [packed, decide_eq_decide]
    omega

/-- The neighbors on either side of a single transfer site use at most two
controls. All controls are indices of that site's child register. -/
theorem packed_boundary_controls_card {m : ℕ} (site : Fin m) :
    (packedBoundaryControls site).card ≤ 2 := by
  have hsub : (packedBoundaryControls site).image Fin.val ⊆
      ({site.val - 1, site.val + 1} : Finset ℕ) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simp only [packedBoundaryControls, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    (packedBoundaryControls site).card = ((packedBoundaryControls site).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ 2 := by simp

/-- For two packed children, the block-local controls use at most four bits.
Among all valid child weights, the controls together with the two support
bits select exactly the two representatives related by an excitation
transfer. The type of each site enforces the corresponding child boundary. -/
theorem packed_transfer_isolation {mL mR : ℕ} (left : Fin mL) (right : Fin mR) :
    (packedBoundaryControls left).card + (packedBoundaryControls right).card ≤ 4 ∧
    ∀ (u v : ℕ), u ≤ mL → v ≤ mR →
      (PackedBoundaryMatch left (packed mL u) ∧
        PackedBoundaryMatch right (packed mR v) ∧ packed mL u left ≠ packed mR v right ↔
      (u = mL - left.val - 1 ∧ v = mR - right.val) ∨
        (u = mL - left.val ∧ v = mR - right.val - 1)) := by
  refine ⟨by have := packed_boundary_controls_card left
             have := packed_boundary_controls_card right
             omega, ?_⟩
  intro u v hu hv
  rw [packed_boundary_match_iff left hu, packed_boundary_match_iff right hv]
  have hleft := left.isLt
  have hright := right.isLt
  have lowL : packed mL (mL - left.val - 1) left = false := by
    simp [packed, show ¬ mL - (mL - left.val - 1) ≤ left.val by omega]
  have highL : packed mL (mL - left.val) left = true := by
    simp [packed, show mL - (mL - left.val) ≤ left.val by omega]
  have lowR : packed mR (mR - right.val - 1) right = false := by
    simp [packed, show ¬ mR - (mR - right.val - 1) ≤ right.val by omega]
  have highR : packed mR (mR - right.val) right = true := by
    simp [packed, show mR - (mR - right.val) ≤ right.val by omega]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, h⟩
    · simp [lowL, lowR] at h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · simp [highL, highR] at h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [lowL, highR]
    · simp [highL, lowR]

end Qatlib.Papers.ProbStructure26.StatePrep
