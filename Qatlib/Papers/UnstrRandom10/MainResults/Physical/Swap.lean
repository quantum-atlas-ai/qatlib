/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TrialEnergy
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Events
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A family of inputs with a common comparison Hamiltonian

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace Crossing

variable {x y z : Bits n} {g d r : ℝ}


/-- Group words by their cost, placing the origin in the first group. -/
def band (x : Bits n) := max 1 (weight x)

/-- Exactly the levels from one to n need to be tested. -/
theorem band_range (hn : 0 < n) (x : Bits n) : 1 ≤ band x ∧ band x ≤ n :=
  ⟨le_max_left _ _,max_le hn (weight_le x)⟩

/-- Fill the unique zero of the scrambled diagonal by the common group level. -/
def filled (π : Equiv.Perm (Bits n)) (m : ℕ) (z : Bits n) : ℝ :=
  if z = π (origin n) then (m:ℝ) else cost π z

/-- An involution on the permutation sample space, acting on the input side. -/
def toggle (x : Bits n) : Equiv.Perm (Equiv.Perm (Bits n)) where
  toFun π := (Equiv.swap (origin n) x).trans π
  invFun π := (Equiv.swap (origin n) x).trans π
  left_inv π := by ext; simp
  right_inv π := by ext; simp

/-- The minimum after transposing the chosen input with the origin. -/
theorem toggle_zero (π : Equiv.Perm (Bits n)) (x : Bits n) :
    toggle x π (origin n) = π x := by
  change π (Equiv.swap (origin n) x (origin n)) = _
  rw [Equiv.swap_apply_left]

/-- After changing the input permutation, only the chosen output site
differs from the filled potential. This includes x equal to the origin. -/
theorem fill_difference (π : Equiv.Perm (Bits n)) (x z : Bits n) :
    filled π (band x) z - cost (toggle x π) z =
      if z = π x then (band x:ℝ) else 0 := by
  change filled π _ z - (weight (Equiv.swap (origin n) x (π.symm z)):ℝ) = _
  by_cases hx : x = origin n
  · subst x
    simp only [Equiv.swap_self, Equiv.refl_apply,filled,cost]
    split
    · rename_i hz
      rw [hz,π.symm_apply_apply,weight_origin,Nat.cast_zero,sub_zero]
    · ring
  have hm : band x = weight x := max_eq_right (Nat.one_le_iff_ne_zero.mpr (mt zero_weight.mp hx))
  by_cases hz : z = π x
  · subst z
    simp [filled,cost,hm,hx,weight_origin]
  by_cases hi : z = π (origin n)
  · subst z
    simp [filled,hm,Ne.symm hx]
  have ha : π.symm z ≠ origin n := fun h => hi ((π.symm_apply_eq).mp h)
  have hb : π.symm z ≠ x := fun h => hz ((π.symm_apply_eq).mp h)
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  simp [filled,cost,hz,hi]

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
