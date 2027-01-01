/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Metropolis
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Product bit laws and the initial distribution in Section 3

The probability generating function for the Hamming weight is a
product even when the individual probabilities are different.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing

open Finset

variable {n : ℕ}

/-- The state space consists of all n-bit strings. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Flip exactly the selected bit. -/
def flip (i : Fin n) (z : Bits n) : Bits n := Function.update z i (!z i)

/-- The selected coordinate changes value. -/
theorem flip_here (i : Fin n) (z : Bits n) : flip i z i = !z i := by simp [flip]

/-- All other coordinates are left alone. -/
theorem flip_else {i j : Fin n} (h : j ≠ i) (z : Bits n) : flip i z j = z j :=
  Function.update_of_ne h _ _

/-- Flipping a fixed bit permutes the hypercube by an involution. -/
def flipPerm (i : Fin n) : Equiv.Perm (Bits n) :=
  Function.Involutive.toPerm (flip i) (by
    intro z
    funext j
    by_cases h : j = i
    · subst j
      simp [flip_here]
    · rw [flip_else h,flip_else h])

/-- A single-bit proposal changes the Hamming weight by one, with
direction determined by the old value at the chosen coordinate. -/
theorem flip_weight (i : Fin n) (z : Bits n) :
    hammingWeight (flip i z) + bitToNat (z i) = hammingWeight z + bitToNat (!z i) := by
  unfold hammingWeight
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => bitToNat (z j)) (mem_univ i),
    flip_here]
  have he : (∑ j ∈ univ.erase i, bitToNat (flip i z j)) =
      ∑ j ∈ univ.erase i, bitToNat (z j) := by
    exact sum_congr rfl fun j hj => by rw [flip_else (mem_erase.mp hj).1]
  rw [he]
  omega

/-- Each site contributes at most one unit of Hamming weight. -/
theorem weight_le (z : Bits n) : hammingWeight z ≤ n := by
  have h (i) : bitToNat (z i) ≤ 1 := by cases z i <;> simp [bitToNat]
  simpa [hammingWeight] using sum_le_sum (s := univ) (fun i _ => h i)

/-- Bernoulli mass at one bit. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- Point mass for independently initialized bits. -/
def law (p : Fin n → ℝ) (z : Bits n) : ℝ := ∏ i, bern (p i) (z i)

/-- Expectation under the specified bit law. -/
def avg (p : Fin n → ℝ) (f : Bits n → ℝ) : ℝ := ∑ z, law p z * f z

/-- The initial probabilities in the paper. -/
def fair (n : ℕ) : Fin n → ℝ := fun _ => 1/2

/-- All strings have the same initial probability. -/
theorem fair_mass (z : Bits n) : law (fair n) z = (1/2:ℝ)^n := by
  have h (i) : bern (fair n i) (z i) = 1/2 := by
    unfold bern fair
    split <;> norm_num
  simp [law,h]

/-- Each string has nonnegative mass for physical probabilities. -/
theorem law_nonneg {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (z : Bits n) :
    0 ≤ law p z := by
  apply prod_nonneg
  intro i _
  unfold bern
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

/-- The total mass is one. -/
theorem law_total (p : Fin n → ℝ) : ∑ z, law p z = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun i b => bern (p i) b)]
  simp [bern]

/-- The probability generating function of the Hamming weight. -/
theorem generating (p : Fin n → ℝ) (t : ℝ) :
    avg p (fun z => t^hammingWeight z) = ∏ i, (p i*t + (1-p i)) := by
  unfold avg law hammingWeight
  have he (z : Bits n) :
      (∏ i, bern (p i) (z i)) * t^(∑ i, bitToNat (z i)) =
      ∏ i, (bern (p i) (z i) * t^bitToNat (z i)) := by
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  simp only [he]
  rw [← Fintype.prod_sum (fun i b => bern (p i) b * t^bitToNat b)]
  simp [bern,bitToNat]

/-- Expected values respect pointwise order for physical bit laws. -/
theorem avg_mono {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {f g : Bits n → ℝ} (h : ∀ z, f z ≤ g z) : avg p f ≤ avg p g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (law_nonneg hp z)

/-- An additive uniform allowance is paid once. -/
theorem avg_add (p : Fin n → ℝ) (f : Bits n → ℝ) (c : ℝ) :
    avg p (fun z => f z + c) = avg p f + c := by
  simp only [avg,mul_add,sum_add_distrib,← sum_mul,law_total,one_mul]

/-- Scale a continuation by a common constant. -/
theorem avg_scale (p : Fin n → ℝ) (f : Bits n → ℝ) (c : ℝ) :
    avg p (fun z => c * f z) = c * avg p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- The uniform input is a physical bit law. -/
theorem fair_bounds (n : ℕ) (i : Fin n) : fair n i ∈ Set.Icc (0:ℝ) 1 := by
  norm_num [fair]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing
