/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.StoquasticVariational
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The labelled binary cube and single spin flips

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ}

/-- The basis consists of full strings. The permutation acts on this type. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- The all-zero word. -/
def origin (n : ℕ) : Bits n := fun _ => false

/-- The number of one bits before any permutation. -/
def weight (x : Bits n) : ℕ := ∑ i, (x i).toNat

/-- The permutation of basis labels induced by Pauli X on one site. -/
def turn (i : Fin n) (x : Bits n) : Bits n :=
  fun j => if j = i then !(x j) else x j

/-- Number of labels before scrambling. -/
theorem size_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  simp [Bits]

/-- Every flip is its own inverse. -/
theorem turn_twice (i : Fin n) (x : Bits n) : turn i (turn i x) = x := by
  funext j
  by_cases hj : j = i <;> simp [turn,hj]

/-- There are no loops. -/
theorem turn_ne (i : Fin n) (x : Bits n) : turn i x ≠ x := by
  intro h
  have e := congrFun h i
  cases hi : x i <;> simp [turn,hi] at e

/-- Distinct indices give distinct neighbors at each fixed root. -/
theorem turn_injective (x : Bits n) : Function.Injective (fun i => turn i x) := by
  intro i j h
  by_contra hij
  have e := congrFun h i
  cases hi : x i <;> simp [turn,hi,hij] at e

/-- Reversibility of a specified edge. -/
theorem turn_eq {i : Fin n} {x y : Bits n} : turn i x = y ↔ turn i y = x := by
  constructor <;> rintro rfl <;> exact turn_twice _ _

/-- Reindexing by a spin flip preserves the counting measure. -/
def turnPerm (i : Fin n) : Equiv.Perm (Bits n) :=
  ⟨turn i, turn i, turn_twice i, turn_twice i⟩

/-- The cost is zero at the distinguished input. -/
theorem weight_origin (n : ℕ) : weight (origin n) = 0 := by
  simp [weight,origin]

/-- There is only one word of zero cost. -/
theorem zero_weight {x : Bits n} : weight x = 0 ↔ x = origin n := by
  refine ⟨fun h => ?_,fun h => h ▸ weight_origin n⟩
  funext i
  have hi : (x i).toNat ≤ weight x :=
    Finset.single_le_sum (f := fun j => (x j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h] at hi
  cases hx : x i <;> simp_all [origin]

/-- The possible energies range from zero to the number of spins. -/
theorem weight_le (x : Bits n) : weight x ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases x i <;> decide
    _ = n := by simp

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
