/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Mixing
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Moments
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Rotated observables on a single pair of indices

The remaining endpoint algebra uses the four basis matrices at each
site. Products below are entrywise, as required by the phase factors.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

open Complex (I)

variable (θ : ℝ) (a : Index)

/-- The first mixer rotates Pauli Z into the Z and Y directions. -/
theorem rotate_z :
    ∑ b, mix θ a b * z b =
      (Real.cos (2*θ) : ℂ) * z a + (Real.sin (2*θ) : ℂ) * y a := by
  rw [sum_index]
  simp only [z,opposite_one,same_one,mul_zero,zero_mul,one_mul,Finset.sum_const_zero,add_zero]
  exact mix_sign θ a

/-- The rotation fixes Pauli X. -/
theorem rotate_x : ∑ b, mix θ a b * x b = x a := by
  have h := Complex.sin_sq_add_cos_sq (θ : ℂ)
  rcases a with ⟨_|_,_|_⟩ <;>
    simp [Fintype.sum_prod_type,mix,q,x] <;> ring_nf <;> rw [Complex.I_sq] <;>
    linear_combination h

/-- The rotation sends Pauli Y into the Y and negative Z directions. -/
theorem rotate_y :
    ∑ b, mix θ a b * y b =
      (Real.cos (2*θ) : ℂ) * y a - (Real.sin (2*θ) : ℂ) * z a := by
  rcases a with ⟨_|_,_|_⟩ <;>
    simp [Fintype.sum_prod_type,mix,q,z,y,x,one,Message.spin,Real.cos_two_mul',
      Real.sin_two_mul] <;> ring_nf <;> first
      | rw [Complex.I_sq]; ring
      | rw [show I^3 = -I by rw [pow_succ,Complex.I_sq,neg_one_mul]]; ring

/-- Entrywise off-diagonal support of Pauli X. -/
theorem x_same (j : Bool) : x (same j) = 0 := by simp [x]

/-- Unit entries of the X readout at flipped indices. -/
theorem x_opposite (j : Bool) : x (opposite j) = 1 := by cases j <;> simp [x]

/-- The imaginary sign squares to minus one. -/
theorem y_square (j : Bool) : y (opposite j) ^ 2 = -1 := by
  cases j <;> simp [y,Message.spin,x]

/-- Split an endpoint cost phase in the four basis matrices. -/
theorem factor_basis (t : ℝ) (b : Index) :
    factor t a b =
      one a * one b + x a * x b +
      Real.cos t * (one a * x b + x a * one b) +
      Real.sin t * (z a * y b + y a * z b) := by
  rcases classify b with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [phase_diagonal,overlap]
    simp only [z,y,x_same,same_one,one_mul,mul_one,mul_zero,add_zero,zero_add]
    ring
  · rw [phase_cross]
    simp only [z,y,x_opposite,opposite_one,mul_one,mul_zero,zero_mul,add_zero,zero_add]
    ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
