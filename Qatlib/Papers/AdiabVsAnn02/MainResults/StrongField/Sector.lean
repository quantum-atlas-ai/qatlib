/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The rotated symmetric sector is a real orthogonal copy of itself
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Annealing WeightSector Finset Matrix Real

variable {n : ℕ} {d s : ℝ}

/-- The standard Hamming-weight embedding preserves real inner products. -/
theorem basis_dot (x y : Fin (n+1) → ℝ) :
    (basis n *ᵥ x) ⬝ᵥ (basis n *ᵥ y) = x ⬝ᵥ y := by
  let f (i : Fin (n+1)) := (√(Nat.choose n i.val:ℝ))⁻¹*x i *
    ((√(Nat.choose n i.val:ℝ))⁻¹*y i)
  have h (z : Bits n) : (basis n *ᵥ x) z*(basis n *ᵥ y) z = f (index z) := by
    rw [expand,expand]
    rfl
  simp only [dotProduct,h]
  rw [grouped]
  refine sum_congr rfl fun i _ => ?_
  have hp := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  unfold f
  calc
    _ = (Nat.choose n i.val:ℝ)*((√(Nat.choose n i.val:ℝ))⁻¹)^2*(x i*y i) := by ring
    _ = _ := by rw [inv_pow,sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity),one_mul]

/-- The weight embedding distinguishes vectors at all n, including zero. -/
theorem basis_injective : Function.Injective ((basis n).mulVec) := by
  intro x y h
  have hv : x ⬝ᵥ (x-y) = y ⬝ᵥ (x-y) := by
    rw [← basis_dot x,← basis_dot y,h]
  have he : (x-y) ⬝ᵥ (x-y) = 0 := by rw [sub_dotProduct,hv,sub_self]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp he)

private theorem project {v : Bits n → ℝ}
    (hv : ∀ z y : Bits n, hammingWeight z = hammingWeight y → v z = v y) :
    basis n *ᵥ ((basis n)ᵀ *ᵥ v) = v := by
  funext z
  let a := (√(Nat.choose n (hammingWeight z):ℝ))⁻¹
  have h (y : Bits n) : (basis n)ᵀ (index z) y*v y =
      Annealing.Barrier.mark (hammingWeight z) y*(a*v z) := by
    by_cases hy : hammingWeight y = hammingWeight z
    · rw [hv y z hy]
      simp [basis,Annealing.Barrier.mark,hy,a,index]
    · have he : index z ≠ index y := fun e => hy (congrArg Fin.val e).symm
      simp [basis,he,Annealing.Barrier.mark,hy]
  have hp := Nat.choose_pos (weight_le z)
  rw [expand,mulVec,dotProduct]
  simp only [h,← sum_mul]
  change a*(Annealing.Barrier.size n (hammingWeight z)*(a*v z)) = v z
  rw [WeightSector.count (weight_le z)]
  calc
    _ = (Nat.choose n (hammingWeight z):ℝ)*a^2*v z := by ring
    _ = _ := by
      unfold a
      rw [inv_pow,sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity),one_mul]

/-- Orthogonal change of coordinates restricted to symmetric weight layers. -/
def turn (p : ℝ) (x : Fin (n+1) → ℝ) :=
  (basis n)ᵀ *ᵥ (cube p n *ᵥ (basis n *ᵥ x))

/-- The full product transform intertwines the actual symmetric embeddings. -/
theorem turn_embed (p : ℝ) (x : Fin (n+1) → ℝ) :
    basis n *ᵥ turn p x = cube p n *ᵥ (basis n *ᵥ x) :=
  project (fun _ _ h => symmetric p x h)

/-- Reversibility in the reduced coordinates. -/
theorem turn_twice {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Fin (n+1) → ℝ) :
    turn p (turn p x) = x := by
  apply basis_injective
  rw [turn_embed,turn_embed,cube_twice hp]

/-- Orthogonality of the symmetric change of coordinates. -/
theorem turn_dot {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (x y : Fin (n+1) → ℝ) :
    turn p x ⬝ᵥ turn p y = x ⬝ᵥ y := by
  rw [← basis_dot (turn p x),turn_embed,turn_embed,cube_dot hp,basis_dot]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
