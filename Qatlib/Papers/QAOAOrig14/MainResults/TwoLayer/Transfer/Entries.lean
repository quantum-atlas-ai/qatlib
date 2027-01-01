/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Dressed
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Formula

@[expose] public section

/-!
# Explicit coefficients of each root readout

Evaluate the even and odd parts on the two diagonals of the two-by-two
matrix. The resulting real coefficients use the physical angle order.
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

variable (θ t r : ℝ) (i : Bool)

private theorem even_cross :
    evenPart θ t r (opposite i) =
      ((Real.cos r : ℂ) * Real.cos t)^2 +
      ((Real.sin r : ℂ) * Real.cos (2*θ) * Real.sin t)^2 := by
  rw [evenPart,overlap_opposite,z,opposite_one,zero_mul,mul_zero,sub_zero,
    ← mul_assoc _ _ (y (opposite i)),mul_pow _ (y (opposite i)),y_square]
  ring

private theorem odd_cross :
    oddPart θ t r (opposite i) = 2 * (Real.cos r : ℂ) * Real.cos t *
      Real.sin r * Real.cos (2*θ) * Real.sin t * y (opposite i) := by
  rw [oddPart,overlap_opposite,z,opposite_one]
  ring

/-- The dressed X readout is a real combination of the identity and X. -/
theorem pauli_x (a : Index) :
    dress θ t r a x =
      (Numeric.xDiagonal (Real.sin (2*θ)) (Real.sin t) (Real.cos t)
        (Real.cos r) (Real.sin r) : ℂ) * one a +
      (Numeric.xOff (Real.cos (2*θ)) (Real.sin t) (Real.cos t)
        (Real.cos r) (Real.sin r) : ℂ) * x a := by
  rw [dress_x,Numeric.xDiagonal,Numeric.xOff]
  push_cast
  rcases classify a with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [x_same,same_one,mul_zero,oddPart,overlap_same,y,z,x_same,same_one]
    cases j <;> simp [Message.spin] <;> ring
  · rw [even_cross,odd_cross,opposite_one,x_opposite,z,opposite_one,zero_mul,mul_zero,
      sub_zero,mul_zero]
    push_cast
    ring_nf
    rw [y_square]
    ring

/-- The dressed Y readout is a real combination of Z and Y. -/
theorem pauli_y (a : Index) :
    dress θ t r a y =
      (Numeric.yDiagonal (Real.sin (2*θ)) (Real.sin t) (Real.cos t)
        (Real.cos r) (Real.sin r) : ℂ) * z a +
      (Numeric.yOff (Real.cos (2*θ)) (Real.sin t) (Real.cos t)
        (Real.cos r) (Real.sin r) : ℂ) * y a := by
  rw [dress_y,Numeric.yDiagonal,Numeric.yOff]
  push_cast
  rcases classify a with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [x_same,mul_zero,sub_zero,evenPart,overlap_same,y,z,x_same,same_one]
    cases j <;> simp [Message.spin] <;> ring
  · rw [even_cross,odd_cross,z,opposite_one,x_opposite]
    push_cast
    ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
