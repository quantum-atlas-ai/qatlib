/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Shape
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The four higher arities displayed in Figure 6

The chart parameters and polynomial identities are checked separately
at each arity. The same analytic comparison applies to all four.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

/-- Chart for Max-3-XORSAT. -/
def three : Shape := ⟨2,1,0,1⟩

/-- Chart for Max-4-XORSAT. -/
def four : Shape := ⟨3,4,0,1/2⟩

/-- Chart for Max-5-XORSAT. -/
def five : Shape := ⟨4,10,1,1/2⟩

/-- Chart for Max-6-XORSAT. -/
def six : Shape := ⟨5,20,6,1/3⟩

/-- Verified polynomial and shape constraints at arity three. -/
theorem three_valid : three.Valid := by
  constructor <;> norm_num [three,A,q]
  intro w z h
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re]
  linear_combination -w.im * h

/-- Verified polynomial and shape constraints at arity four. -/
theorem four_valid : four.Valid := by
  constructor <;> norm_num [four,A,q]
  intro w z h
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re]
  linear_combination -4*w.re*w.im * h

/-- Verified polynomial and shape constraints at arity five. -/
theorem five_valid : five.Valid := by
  constructor <;> norm_num [five,A,q]
  intro w z h
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re]
  linear_combination w.im*(-10*w.re^2 + w.im^2 + z*w.re^2) * h

/-- Verified polynomial and shape constraints at arity six. -/
theorem six_valid : six.Valid := by
  constructor <;> norm_num [six,A,q]
  intro w z h
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re]
  linear_combination w.re*w.im*(-20*w.re^2 + 6*(w.im^2 + z*w.re^2)) * h

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
