/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.AllPairsDefs

/-!
# Coordinate flips and antipodal points

Flipping the differing coordinates carries one cube point to the other.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

open Finset

section NoFintype

variable {ι : Type*} [DecidableEq ι]

/-- The resulting bit is complemented exactly on the set of coordinates being flipped. -/
lemma flipSet_apply (x : Cube ι) (S : Finset ι) (i : ι) :
    flipSet x S i = if i ∈ S then !(x i) else x i := rfl

/-- Flipping the empty set of coordinates fixes the point. -/
lemma flipSet_empty (x : Cube ι) : flipSet x ∅ = x := by
  funext i
  simp [flipSet]

/-- Flipping the same coordinates twice recovers the original point. -/
lemma flipSet_flipSet_self (x : Cube ι) (S : Finset ι) : flipSet (flipSet x S) S = x := by
  funext i
  by_cases h : i ∈ S <;> simp [flipSet, h]

end NoFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Flipping all coordinates gives the antipode. -/
lemma antipode_eq_flipSet_univ (x : Cube ι) : antipode x = flipSet x univ := by
  funext i
  simp [flipSet, antipode]

/-- The coordinates that differ after a set flip are precisely the flipped coordinates. -/
lemma diffSet_flipSet (x : Cube ι) (S : Finset ι) : diffSet x (flipSet x S) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [diffSet, flipSet, h]

/-- Flipping the difference set carries the first point to the second. -/
lemma flipSet_diffSet (x y : Cube ι) : flipSet x (diffSet x y) = y := by
  funext i
  by_cases h : x i = y i
  · simp [flipSet, diffSet, h]
  · have h' : (!(x i)) = y i := by
      cases hx : x i <;> cases hy : y i <;> simp_all
    simp [flipSet, diffSet, h, h']

omit [DecidableEq ι] in
/-- A coordinate is in the difference set exactly when its two bits differ. -/
lemma mem_diffSet {x y : Cube ι} {i : ι} : i ∈ diffSet x y ↔ x i ≠ y i := by
  simp [diffSet]

/-- A point belongs to the zone precisely when it and its antipode have the specified opposing outputs. -/
lemma mem_zone {g : Cube ι → Bool} {u : Cube ι} :
    u ∈ zone g ↔ g u = true ∧ g (antipode u) = false := by
  simp [zone]

/-- A Boolean cube has two to the number of coordinates many points. -/
lemma card_cube : Fintype.card (Cube ι) = 2 ^ Fintype.card ι := by
  simp [Cube]

end Qatlib.Papers.Influence26.InfluenceBound
