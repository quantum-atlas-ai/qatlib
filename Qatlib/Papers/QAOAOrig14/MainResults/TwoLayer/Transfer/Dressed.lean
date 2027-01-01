/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Rotation
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Branch

@[expose] public section

/-!
# Endpoint observables with two identical branches

For fixed incoming indices, the two branches contribute a square.
On the off-diagonal part this square splits into its even and odd parts.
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
variable (θ t r : ℝ) (a : Index)

/-- Contribution carried by the identity part of the external phase. -/
def evenPart :=
  (Real.cos r * overlap t a)^2 -
    (Real.sin r * ((Real.cos (2*θ) : ℂ) * Real.sin t * y a -
      (Real.sin (2*θ) : ℂ) * (Real.cos t : ℂ)^2 * Real.sin t * z a))^2

/-- Contribution carried by the sign part of the external phase. -/
def oddPart :=
  2 * (Real.cos r * overlap t a) *
    (Real.sin r * ((Real.cos (2*θ) : ℂ) * Real.sin t * y a -
      (Real.sin (2*θ) : ℂ) * (Real.cos t : ℂ)^2 * Real.sin t * z a))

private theorem off_parts (i : Bool) :
    middleWeight θ t r a (opposite i)^2 =
      evenPart θ t r a + y (opposite i) * oddPart θ t r a := by
  rw [middleWeight,overlap_opposite,evenPart,oddPart,add_sq,
    mul_pow (Real.sin r * y (opposite i)),mul_pow _ (y (opposite i)),y_square]
  ring

private theorem on_part (i : Bool) :
    middleWeight θ t r a (same i)^2 = overlap t a ^ 2 := by
  rw [middleWeight,overlap_same,y,x_same]
  simp

/-- The physical mixer amplitude weighted by both outgoing branches. -/
def coefficient (b : Index) := mix θ a b * (middleWeight θ t r a b)^2

/-- Sum a chosen central readout against the weighted mixer. -/
def dress (F : Index → ℂ) := ∑ b, coefficient θ t r a b * F b

/-- No branch changes an identity insertion at a root. -/
theorem dress_one : dress θ t r a one = one a := by
  rw [dress,← weight_one t a,← mix_one θ a,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases classify b with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [coefficient,on_part]
    ring
  · rw [opposite_one,mul_zero,mul_zero,zero_mul]

/-- The dressed Z insertion contains one surviving overlap square. -/
theorem dress_z : dress θ t r a z = weightedZ θ t a := by
  rw [dress,← weight_read,readZ,← rotate_z,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases classify b with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [coefficient,on_part]
    ring
  · rw [z,opposite_one,zero_mul,mul_zero,mul_zero,zero_mul]

/-- The two off-diagonal matrix entries give the even and odd terms
of the dressed Pauli X readout. -/
theorem dress_x :
    dress θ t r a x = evenPart θ t r a * x a +
      oddPart θ t r a * ((Real.cos (2*θ) : ℂ) * y a - (Real.sin (2*θ) : ℂ) * z a) := by
  rw [dress,← rotate_x θ a,← rotate_y,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases classify b with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [y,x_same];ring
  · rw [coefficient,off_parts,x_opposite]
    ring

/-- The minus sign in the odd term is the square of the imaginary
off-diagonal Pauli Y entry. -/
theorem dress_y :
    dress θ t r a y =
      evenPart θ t r a * ((Real.cos (2*θ) : ℂ) * y a - (Real.sin (2*θ) : ℂ) * z a) -
      oddPart θ t r a * x a := by
  rw [dress,← rotate_y,← rotate_x θ a,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases classify b with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [y,x_same];ring
  · rw [coefficient,off_parts,x_opposite]
    linear_combination mix θ a (opposite i) * oddPart θ t r a * y_square i

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
