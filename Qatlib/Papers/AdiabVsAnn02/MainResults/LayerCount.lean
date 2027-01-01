/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricSuccess
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ProductStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Layer sizes for uniform Metropolis proposals

The proof counts upward and downward edges of the hypercube by
the same coordinate involutions as the actual update rule in Eq. (10).
It applies to every finite cost that depends on Hamming weight.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Finset
variable {n w : ℕ}

/-- The indicator of a fixed Hamming layer. -/
def mark (w : ℕ) (z : Bits n) : ℝ := if hammingWeight z=w then 1 else 0

/-- The layer size, expressed as a sum over the actual string space. -/
def size (n w : ℕ) := ∑ z : Bits n, mark w z

/-- An individual layer indicator is a probability. -/
theorem mark_bounds (w : ℕ) (z : Bits n) : mark w z ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark
  split <;> simp

/-- No layer has negative size. -/
theorem size_nonneg (n w : ℕ) : 0 ≤ size n w :=
  sum_nonneg fun z _ => (mark_bounds w z).1

/-- The number of active sites is the current Hamming weight. -/
theorem active (z : Bits n) : ∑ i, (bitToNat (z i):ℝ) = hammingWeight z := by
  simp [hammingWeight]

/-- The number of inactive sites is the complementary weight. -/
theorem inactive (z : Bits n) : ∑ i, (1-(bitToNat (z i):ℝ)) = (n:ℝ)-hammingWeight z := by
  rw [sum_sub_distrib,active]
  simp

private theorem flip_mark (i : Fin n) (z : Bits n) (w : ℕ) :
    mark w z * (1-(bitToNat (z i):ℝ)) =
      mark (w+1) (flip i z) * bitToNat (flip i z i) := by
  have h := flip_weight i z
  cases h₀ : z i <;> simp [h₀,bitToNat] at h <;> simp [mark,h,h₀,flip_here,bitToNat]

/-- The same edge count taken from its two endpoints gives the
finite binomial recurrence without a distributional assumption. -/
theorem layer_step (n w : ℕ) :
    size n w*((n:ℝ)-w) = size n (w+1)*((w:ℝ)+1) := by
  have h₁ (z : Bits n) : mark w z*((n:ℝ)-w) =
      ∑ i, mark w z*(1-(bitToNat (z i):ℝ)) := by
    rw [← mul_sum,inactive]
    unfold mark
    split <;> simp_all
  have h₂ (z : Bits n) : mark (w+1) z*((w:ℝ)+1) =
      ∑ i, mark (w+1) z*bitToNat (z i) := by
    rw [← mul_sum,active]
    unfold mark
    split
    · rename_i h
      rw [h,Nat.cast_succ]
    · simp
  have he (i : Fin n) :
      ∑ z : Bits n, mark w z*(1-(bitToNat (z i):ℝ)) =
      ∑ z : Bits n, mark (w+1) z*bitToNat (z i) := by
    simp only [flip_mark]
    exact Equiv.sum_comp (flipPerm i) (fun z => mark (w+1) z*bitToNat (z i))
  simp only [size,sum_mul,h₁,h₂]
  rw [sum_comm, sum_comm (f := fun z : Bits n => fun i => mark (w+1) z*bitToNat (z i))]
  exact sum_congr rfl fun i _ => he i

/-- Every valid layer has at least one state. -/
theorem size_pos (hw : w ≤ n) : 0 < size n w := by
  induction w with
  | zero =>
    let z : Bits n := fun _ => false
    have h : mark 0 z = 1 := by simp [z,mark,hammingWeight,bitToNat]
    exact lt_of_lt_of_le (by rw [h]; norm_num : 0 < mark 0 z)
      (single_le_sum (f := mark 0) (fun y _ => (mark_bounds 0 y).1) (mem_univ z))
  | succ w ih =>
    have he : 0 < (n:ℝ)-w := sub_pos.mpr (by exact_mod_cast hw)
    have hp := mul_pos (ih (by omega)) he
    rw [layer_step] at hp
    exact pos_of_mul_pos_left hp (by positivity)

/-- A uniform string lies in any one specified layer with probability
at most one. -/
theorem fair_size (n w : ℕ) : (1/2:ℝ)^n*size n w ≤ 1 := by
  apply le_trans _ (law_total (fair n)).le
  rw [size,mul_sum]
  apply sum_le_sum
  intro z _
  rw [fair_mass]
  exact mul_le_of_le_one_right (by positivity) (mark_bounds w z).2

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
