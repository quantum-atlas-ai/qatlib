/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.DyadicValue.Components

@[expose] public section

/-!
# Combining signed bit planes into complex entries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.DyadicValue

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults

variable {D d n b l m : ℕ} {M x : ℝ} {z : ℂ}

/-- Scalar phase distinguishing the two complex components. -/
def axis (s : Bool) : ℂ := if s then Complex.I else 1

theorem axis_norm (s : Bool) : ‖axis s‖ = 1 := by
  cases s <;> simp [axis]

/-- Positive magnitude associated to a digit of the answer. -/
def weight (M : ℝ) (b : ℕ) (i : Fin (b+1)) := step M b * 2^i.val

/-- Each contribution is a fixed scalar times a signed binary digit. -/
def signed (M : ℝ) (b : ℕ) (z : ℂ) (s : Bool) (i : Fin (b+1)) : ℂ :=
  if bits M b z s (some i) then Native.sign (bits M b z s none) else 0

theorem sum_component (h : 0 < M) (hz : ‖z‖ ≤ M) (b : ℕ) (s : Bool) :
    (∑ i : Fin (b+1), (weight M b i:ℂ) * signed M b z s i) =
      (truncate M b (component z s):ℂ) := by
  let x := component z s
  let k := magnitude M b x
  have hk : k < 2^(b+1) := fits h b (bounded hz s)
  have he (i : Fin (b+1)) :
      (weight M b i:ℂ) * signed M b z s i =
        ((step M b * digit k i.val : ℝ) : ℂ) * Native.sign (decide (x < 0)) := by
    change _ * (if k.testBit i.val then Native.sign (decide (x < 0)) else 0) = _
    cases hu : k.testBit i.val <;> simp [digit,hu,weight]
  simp only [he,←Finset.sum_mul,←Complex.ofReal_sum,←Finset.mul_sum,reconstruct hk]
  by_cases hu : x < 0
  · simp [truncate,x,k,Native.sign,show component z s < 0 from hu]
  · simp [truncate,x,k,Native.sign,show ¬component z s < 0 from hu]

theorem sum_components (h : 0 < M) (hz : ‖z‖ ≤ M) (b : ℕ) :
    (∑ s : Bool, ∑ i : Fin (b+1),
      (axis s * weight M b i) * signed M b z s i) = approximate M b z := by
  simp only [mul_assoc,←Finset.mul_sum,sum_component h hz,Fintype.sum_bool]
  apply Complex.ext <;> simp [axis,component,approximate]

end Qatlib.Papers.LindbladSim16.MainResults.DyadicValue
