/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Lean.Elab.Tactic.Omega

/-!
# A planted simplex boundary in the top skeleton

[StrelchukSubramanianWesolowski2026],
[fixed preprint](https://arxiv.org/pdf/2609.12777v1), Lemma 4.2.
The codimension-one faces of the planted simplex form a nonzero cycle.
Over `ZMod 2` each codimension-two face has exactly two cofaces in this
cycle. Truncating the skeleton removes its possible incoming boundaries.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.BettiHardness26

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The coefficient at a face after summing over all its one-vertex cofaces. -/
def deletionBoundary (chain : Finset V → ZMod 2) (face : Finset V) : ZMod 2 :=
  ∑ v ∈ Finset.univ \ face, chain (insert v face)

/-- The boundary chain of a simplex, in the basis of unordered faces over `ZMod 2`. -/
def simplexBoundary (top face : Finset V) : ZMod 2 :=
  if face ⊆ top ∧ face.card + 1 = top.card then 1 else 0

/-- Every ridge of the planted boundary has even incidence. -/
theorem deletion_boundary_simplexBoundary (top face : Finset V) :
    deletionBoundary (simplexBoundary top) face = 0 := by
  by_cases hsub : face ⊆ top
  · by_cases hcard : face.card + 2 = top.card
    · have hs : (Finset.univ \ face).filter (· ∈ top) = top \ face := by
        ext v
        simp [and_comm]
      have hterm : ∀ v ∈ (Finset.univ \ face : Finset V),
          simplexBoundary top (insert v face) = if v ∈ top then 1 else 0 := by
        intro v hv
        have hnot : v ∉ face := (Finset.mem_sdiff.mp hv).2
        simp [simplexBoundary, Finset.insert_subset_iff, hsub,
          Finset.card_insert_of_notMem hnot, hcard]
      unfold deletionBoundary
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hs]
      have hdiff : (top \ face).card = 2 := by
        rw [Finset.card_sdiff_of_subset hsub]
        omega
      simp [hdiff]
      decide
    · unfold deletionBoundary
      apply Finset.sum_eq_zero
      intro v hv
      have hnot : v ∉ face := (Finset.mem_sdiff.mp hv).2
      simp [simplexBoundary, Finset.card_insert_of_notMem hnot, Nat.add_assoc, hcard]
  · unfold deletionBoundary
    apply Finset.sum_eq_zero
    intro v _
    simp [simplexBoundary, Finset.insert_subset_iff, hsub]

omit [Fintype V] in
/-- Removing any vertex exhibits a nonzero coefficient of the cycle. -/
theorem simplexBoundary_erase (top : Finset V) (v : V) (hv : v ∈ top) :
    simplexBoundary top (top.erase v) = 1 := by
  have hcard := Finset.card_erase_of_mem hv
  have hpos := Finset.card_pos.mpr ⟨v, hv⟩
  have hdim : (top.erase v).card + 1 = top.card := by omega
  simp [simplexBoundary, Finset.erase_subset, hdim]

/-- In the codimension-one skeleton, the planted boundary is a nonzero cycle outside the image. -/
theorem planted_boundary_nonbounding (top : Finset V) (h : top.Nonempty) :
    simplexBoundary top ≠ 0 ∧
      (∀ face, deletionBoundary (simplexBoundary top) face = 0) ∧
      ∀ chain : Finset V → ZMod 2,
        (∀ face, top.card ≤ face.card → chain face = 0) →
        (fun face => deletionBoundary chain face) ≠ simplexBoundary top := by
  obtain ⟨v, hv⟩ := h
  have hedge := simplexBoundary_erase top v hv
  have hcard := Finset.card_erase_of_mem hv
  have hpos := Finset.card_pos.mpr ⟨v, hv⟩
  refine ⟨?_, deletion_boundary_simplexBoundary top, ?_⟩
  · intro hz
    rw [congrFun hz (top.erase v)] at hedge
    exact zero_ne_one hedge
  · intro chain htruncate heq
    have hb : deletionBoundary chain (top.erase v) = 0 := by
      unfold deletionBoundary
      apply Finset.sum_eq_zero
      intro u hu
      apply htruncate
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2]
      omega
    exact zero_ne_one (hb.symm.trans ((congrFun heq _).trans hedge))

end Qatlib.Papers.BettiHardness26
