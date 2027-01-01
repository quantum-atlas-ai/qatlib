/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingGrid
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightPath
public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An integer-valued local profile testing the generality of Eq. (27)

Every summand examines at most five bits. The first two indices must
be distinct, and the last three are sampled with replacement. All
ordered index tuples are included in the cost.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Annealing Finset Matrix Coherent Tunneling

namespace Example
variable {n w : ℕ} {u d s : ℝ}

/-- Integer-valued Hamming weight cost. -/
def count (n w : ℕ) := w*(w-1)*(6*(n-w)^3+w^3)

/-- Same cost in the units used for the Hamiltonian diagonal. -/
def cost (n w : ℕ) : ℝ := count n w

/-- The symmetric family uses only nonnegative local integer terms. -/
def term (a b x y z : Bool) : ℕ := bitToNat a*bitToNat b*
  (6*(bitToNat (!x)*bitToNat (!y)*bitToNat (!z))+bitToNat x*bitToNat y*bitToNat z)

/-- The all-zero or all-one pattern on the last three indices
contributes the corresponding cube of a count. -/
theorem triples (x : Bits n) (a b : Bool) :
    (∑ i, ∑ j, ∑ k, term a b (x i) (x j) (x k)) =
      bitToNat a*bitToNat b*(6*(n-hammingWeight x)^3+(hammingWeight x)^3) := by
  have hz : (∑ i, bitToNat (!x i)) = n-hammingWeight x := by
    have h : (∑ i, bitToNat (!x i))+hammingWeight x = n := by
      have hi (i) : bitToNat (!x i)+bitToNat (x i) = 1 := by cases x i <;> rfl
      rw [hammingWeight,← sum_add_distrib]
      simp [hi]
    omega
  simp only [term,← mul_sum,sum_add_distrib,← sum_mul,hz,hammingWeight]
  ring

/-- Number of ordered distinct pairs of active indices. -/
theorem distinct (x : Bits n) :
    (∑ i, ∑ j ∈ univ.erase i, bitToNat (x i)*bitToNat (x j)) =
      hammingWeight x*(hammingWeight x-1) := by
  have h (i : Fin n) : (∑ j ∈ univ.erase i, bitToNat (x i)*bitToNat (x j)) =
      bitToNat (x i)*(hammingWeight x-1) := by
    rw [← mul_sum]
    have hh : bitToNat (x i)+(∑ j ∈ univ.erase i, bitToNat (x j)) = hammingWeight x :=
      add_sum_erase _ (fun j => bitToNat (x j)) (mem_univ i)
    cases h₀ : x i
    · simp [bitToNat]
    · simp [h₀,bitToNat] at hh ⊢
      omega
  simp only [h,← sum_mul,hammingWeight]

/-- Explicit local realization of this symmetric test cost. -/
theorem local_sum (x : Bits n) :
    (∑ i, ∑ j ∈ univ.erase i, ∑ k, ∑ l, ∑ m,
      term (x i) (x j) (x k) (x l) (x m)) = count n (hammingWeight x) := by
  simp only [triples,← sum_mul,distinct,count]

end Example

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
