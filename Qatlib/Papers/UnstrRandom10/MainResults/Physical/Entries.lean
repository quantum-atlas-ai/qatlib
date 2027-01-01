/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Operator
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.BitsTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symmetry, signs, and the two trial vectors

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ}

/-- On a loop the transverse field contributes half the size. -/
theorem field_diagonal (c : Bits n → ℝ) (s : ℝ) (x : Bits n) :
    field c s x x = (1-s)/2*n + s*c x := by
  simp [field,kinetic,hops_diagonal]
  ring

/-- Off the diagonal only coordinate flips contribute. -/
theorem field_off (c : Bits n → ℝ) (s : ℝ) {x y : Bits n} (hne : x ≠ y) :
    field c s x y = -((1-s)/2)*hops n x y := by
  simp [field,kinetic,one_apply,hne]
  ring

/-- Real symmetry of the whole one-parameter family. -/
theorem field_symm (c : Bits n → ℝ) (s : ℝ) (x y : Bits n) :
    field c s y x = field c s x y := by
  by_cases h : x = y
  · exact h ▸ rfl
  rw [field_off _ _ h,field_off _ _ (Ne.symm h),hops_comm y]

/-- Hermiticity for all real interpolation parameters. -/
theorem field_hermitian (c : Bits n → ℝ) (s : ℝ) : (field c s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simpa only [star_trivial] using field_symm c s x y

/-- The off-diagonal sign permits the variational test of Theorem 4. -/
theorem field_sign (c : Bits n → ℝ) {s : ℝ} (hs : s ≤ 1) :
    IsStoquastic (field c s) := by
  refine ⟨field_symm _ _,fun x y h => ?_⟩
  rw [field_off _ _ h]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hops_nonneg _ _)

/-- The transverse field annihilates the constant state. -/
theorem flat_action (c : Bits n → ℝ) (s : ℝ) (x : Bits n) :
    (field c s *ᵥ (fun _ => 1)) x = s*c x := by
  rw [field_action]
  simp

/-- First upper trial value before dividing by the volume. -/
theorem flat_quotient (π : Equiv.Perm (Bits n)) (s : ℝ) :
    qform (model π s) (fun _ => 1) = s*n/2 * (Fintype.card (Bits n):ℝ) := by
  simp only [qform,model,dotProduct,flat_action,one_mul,cost]
  rw [← Finset.mul_sum,weight_total]
  ring

/-- The second trial value, at the scrambled minimum of the diagonal. -/
theorem target_entry (π : Equiv.Perm (Bits n)) (s : ℝ) :
    model π s (π (origin n)) (π (origin n)) = (1-s)/2*n := by
  simp [model,field_diagonal,cost,weight_origin]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
