/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Swap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The endpoint offset and rank-one perturbation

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


/-- Every filled value is at least one. -/
theorem filled_lower (π : Equiv.Perm (Bits n)) (hm : 1 ≤ m) (z : Bits n) :
    1 ≤ filled π m z := by
  unfold filled
  split
  · exact_mod_cast hm
  · rename_i he
    have hz : π.symm z ≠ origin n := fun h => he (π.symm_apply_eq.mp h)
    have hw : 1 ≤ weight (π.symm z) := Nat.one_le_iff_ne_zero.mpr (mt zero_weight.mp hz)
    unfold cost
    exact_mod_cast hw

/-- The filled potential also satisfies the same uniform energy bound. -/
theorem filled_range (π : Equiv.Perm (Bits n)) (hm : m ≤ n) : InRange (filled π m) := by
  intro z
  unfold filled
  split
  · exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hm⟩
  · exact cost_range π z

/-- The comparison differs by one diagonal entry in the original coordinate basis. -/
theorem row_difference (π : Equiv.Perm (Bits n)) (x z : Bits n) (v : Bits n → ℝ) (s : ℝ) :
    (field (filled π (band x)) s *ᵥ v) z - (model (toggle x π) s *ᵥ v) z =
    if z = π x then s*(band x)*v z else 0 := by
  rw [model,field_action,field_action]
  have h := fill_difference π x z
  split <;> rename_i hz <;> simp only [hz,↓reduceIte] at h
  · subst z
    linear_combination s*v (π x) * h
  · linear_combination s*v z * h

/-- Exact bilinear identity for the shared base and each target perturbation. -/
theorem rank_one (π : Equiv.Perm (Bits n)) (x : Bits n) (u v : Bits n → ℝ) (s : ℝ) :
    u ⬝ᵥ (field (filled π (band x)) s *ᵥ v) - u ⬝ᵥ (model (toggle x π) s *ᵥ v) =
    s * band x * u (π x) * v (π x) := by
  rw [← dotProduct_sub,dotProduct]
  simp only [Pi.sub_apply,row_difference,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]
  ring

/-- At the end of the path the comparison ground energy is at least one. -/
theorem filled_end (π : Equiv.Perm (Bits n)) (hm : 1 ≤ m) : 1 ≤ bottom (filled π m) 1 := by
  let c := filled π m
  refine le_trans ?_ (stoquastic_groundEnergy_ge_min_quotient _ (field_sign c le_rfl) _
    (low_is_lowest (field_hermitian c 1)) (fun _ => 1) (fun _ => one_pos))
  apply Finset.le_inf'
  intro i _
  rw [flat_action,one_mul,div_one]
  exact filled_lower π hm _

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
