/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeRange
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LayerCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized symmetric embedding on the full hypercube

This is the isometry from the Hamming-weight basis of Sections 4
and 5 into the space of all bit strings. The normalization follows
from the same reversible edge count as the classical walk.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.WeightSector

open Annealing Barrier Finset Matrix QuantumSpike Real
variable {n w : ℕ}

/-- Label of the occupied weight layer in the reduced matrix. -/
def index (z : Bits n) : Fin (n+1) := ⟨hammingWeight z,Nat.lt_succ_of_le (weight_le z)⟩

/-- The zero layer contains exactly one string. -/
theorem weight_zero (z : Bits n) : hammingWeight z = 0 ↔ z = (fun _ => false) := by
  constructor
  · intro h
    funext i
    have hi : bitToNat (z i) ≤ hammingWeight z :=
      single_le_sum (f := fun j => bitToNat (z j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [h] at hi
    cases hz : z i <;> simp [hz,bitToNat] at hi ⊢
  · rintro rfl
    simp [hammingWeight,bitToNat]

/-- The actual layer cardinality agrees with the binomial coefficient
used to normalize the reduced basis. -/
theorem count (hw : w ≤ n) : size n w = (Nat.choose n w:ℝ) := by
  induction w with
  | zero =>
    simp [size,mark,weight_zero]
  | succ w ih =>
    have he := layer_step n w
    have hc := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_succ_right_eq n w)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : w ≤ n)] at hc
    rw [ih (by omega)] at he
    exact mul_right_cancel₀ (by positivity : (w:ℝ)+1 ≠ 0) (he.symm.trans hc.symm)

/-- Sums of symmetric tests over all strings group exactly by weight. -/
theorem grouped (f : Fin (n+1) → ℝ) :
    ∑ z : Bits n, f (index z) = ∑ i, (Nat.choose n i.val:ℝ)*f i := by
  have h (z : Bits n) : f (index z) = ∑ i, mark i.val z*f i := by
    rw [sum_eq_single_of_mem (index z) (mem_univ _)]
    · simp [mark,index]
    · intro i _ hi
      have hx : hammingWeight z ≠ i.val := fun e => hi (Fin.ext e.symm)
      simp [mark,hx]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,← count (by omega : i.val ≤ n)]
  rfl

/-- Each column is the normalized uniform vector on a Hamming layer. -/
def basis (n : ℕ) : Matrix (Bits n) (Fin (n+1)) ℝ :=
  Matrix.of fun z i => if i=index z then (√(Nat.choose n i.val:ℝ))⁻¹ else 0

/-- Expansion from a weight vector to individual bit strings. -/
theorem expand (v : Fin (n+1) → ℝ) (z : Bits n) :
    (basis n *ᵥ v) z = (√(Nat.choose n (hammingWeight z):ℝ))⁻¹*v (index z) := by
  unfold mulVec dotProduct
  rw [sum_eq_single_of_mem (index z) (mem_univ _)]
  · simp [basis,index]
  · intro i _ hi
    simp [basis,hi]

/-- At bias one half the binomial transform cancels the layer
multiplicity and leaves a single uniform string amplitude. -/
theorem uniform_dress (n : ℕ) (f : ℕ → ℝ) (z : Bits n) :
    (basis n *ᵥ dress n (1/2) f) z = √((1/2:ℝ)^n)*f (hammingWeight z) := by
  have h := weight_le z
  have hc := Nat.choose_pos h
  have hu : root n (1/2) (hammingWeight z) =
      √(Nat.choose n (hammingWeight z):ℝ)*√((1/2:ℝ)^n) := by
    unfold root Coherent.mass
    rw [show (1:ℝ)-1/2=1/2 by norm_num,mul_assoc,← pow_add,Nat.add_sub_of_le h,
      sqrt_mul (by positivity)]
  rw [expand,dress,index]
  dsimp only
  rw [hu,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

end Qatlib.Papers.AdiabVsAnn02.MainResults.WeightSector
