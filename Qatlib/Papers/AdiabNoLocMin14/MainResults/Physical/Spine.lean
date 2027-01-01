/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.OrderedGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonduplicated realization of the two branches in section three

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

/-- Label the length by ℓ = k + 2. The left summand accounts for the middle three vertices. -/
abbrev Tree (k : ℕ) := Option Bool ⊕ Bool × Option (Fin (k+1) × Option Bool)

/-- There are exactly \(6\ell-1\) vertices, including both leaves at the middle. -/
theorem size (k : ℕ) : Fintype.card (Tree k) = 6*(k+2)-1 := by
  simp only [Tree,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  omega

/-- The middle of the spine. -/
abbrev apex : Tree k := .inl none

/-- A leaf at the middle of the spine. -/
abbrev middle (b : Bool) : Tree k := .inl (some b)

/-- An endpoint of the spine, labelled B₀. -/
abbrev tip (s : Bool) : Tree k := .inr (s,none)

/-- A spine site with paper index i + 1, away from the center and endpoints. -/
abbrev beam (s : Bool) (i : Fin (k+1)) : Tree k := .inr (s,some (i,none))

/-- One of the two leaves at a noncentral interior site. -/
abbrev leaf (s : Bool) (i : Fin (k+1)) (b : Bool) : Tree k :=
  .inr (s,some (i,some b))

/-- The previous site, one step away from the center. -/
def prev (s : Bool) (i : Fin (k+1)) : Tree k :=
  if h : 0 < i.val then beam s ⟨i.val-1,by omega⟩ else tip s

/-- The next site, one step closer to the center. -/
def inward (s : Bool) (i : Fin (k+1)) : Tree k :=
  if h : i.val < k then beam s ⟨i.val+1,by omega⟩ else apex

/-- Neighbor lists in the drawing on page four. -/
def neighbors : Tree k → Finset (Tree k)
  | .inl none => {beam false (Fin.last k),beam true (Fin.last k),middle false,middle true}
  | .inl (some _) => {apex}
  | .inr (s,none) => {beam s 0}
  | .inr (s,some (i,none)) => {prev s i,inward s i,leaf s i false,leaf s i true}
  | .inr (s,some (i,some _)) => {beam s i}

/-- Cases in the paper's notation for the actual vertex type. -/
@[elab_as_elim] theorem sites {P : Tree k → Prop} (x : Tree k)
    (center : P apex) (inner : ∀ b, P (middle b)) (ends : ∀ s, P (tip s))
    (spine : ∀ s i, P (beam s i)) (leaves : ∀ s i b, P (leaf s i b)) : P x := by
  rcases x with (_|b) | ⟨s,_|⟨i,_|b⟩⟩
  · exact center
  · exact inner b
  · exact ends s
  · exact spine s i
  · exact leaves s i b

/-- The spine continues past the first site with the same indexing also when k is zero. -/
theorem prev_zero (s : Bool) : prev s (0 : Fin (k+1)) = tip s := by simp [prev]

/-- The two sides share just one central site. -/
theorem inward_last (s : Bool) : inward s (Fin.last k) = apex := by simp [inward]

/-- Distinct adjacent sites on either side of a beam. -/
theorem prev_ne (s : Bool) (i : Fin (k+1)) : prev s i ≠ inward s i := by
  unfold prev inward
  split <;> split <;> simp [beam,tip,apex,Fin.ext_iff]

/-- An outward step admits a return step. -/
theorem back_prev (s : Bool) (i : Fin (k+1)) : beam s i ∈ neighbors (prev s i) := by
  unfold prev
  split
  · rename_i h
    let j : Fin (k+1) := ⟨i.val-1,by omega⟩
    have e : inward s j = beam s i := by
      rw [inward,dite_eq_left (show j.val < k from by dsimp [j]; omega)]
      exact congrArg (beam s) (Fin.ext (by dsimp [j]; omega))
    change beam s i ∈ neighbors (beam s j)
    rw [beam,neighbors,e]
    simp [beam]
  · have e : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [e]
    simp [neighbors]

/-- An inward step admits a return step, including at the central site. -/
theorem back_inward (s : Bool) (i : Fin (k+1)) : beam s i ∈ neighbors (inward s i) := by
  unfold inward
  split
  · rename_i h
    let j : Fin (k+1) := ⟨i.val+1,by omega⟩
    have e : prev s j = beam s i := by
      rw [prev,dite_eq_left (show 0 < j.val from Nat.zero_lt_succ _)]
      exact congrArg (beam s) (Fin.ext (by simp [j]))
    change beam s i ∈ neighbors (beam s j)
    rw [beam,neighbors,e]
    simp [beam]
  · have e : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    rw [e]
    cases s <;> simp [neighbors]

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
