/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Selector.Bound
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinguishing tables at the single segment time of Equation (108)

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Filter
variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]


namespace SegmentPrice

/-- The exact duration used in the gate calculation on data of scale one. -/
def duration : ℝ := Real.log 2

theorem half : 1/2 ≤ duration := by
  unfold duration
  linarith only [Real.log_two_gt_d9]

theorem positive : 0 < duration := lt_of_lt_of_le (by norm_num) half

/-- The exponential response has derivative bounded below on the entire bias range. -/
theorem slope {a b : ℝ} (ha : -1 ≤ a) (h : a ≤ b) :
    b-a ≤ 8*(Real.exp (duration*(b-1)) - Real.exp (duration*(a-1))) := by
  have hl : 1/4 ≤ Real.exp (duration*(a-1)) := by
    have he : Real.exp (-(duration+duration)) = 1/4 := by
      rw [Real.exp_neg,Real.exp_add,duration,Real.exp_log (by norm_num)]
      norm_num
    rw [←he,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left ha positive.le]
  have hp := Real.exp_pos (duration*(a-1))
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (duration*(b-a))) hp.le
  rw [←Real.exp_add,show duration*(b-a)+duration*(a-1) = duration*(b-1) by ring] at he
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul half hl (by norm_num : (0:ℝ) ≤ 1/4) positive.le) (sub_nonneg.mpr h)
  linarith only [he,hv]

omit [DecidableEq W] in
/-- The Walsh probe has a scalar response at exactly ln 2. -/
theorem mode (s : Fin m → SignCube W) (hm : 0 < m) (x : Finset W) :
    (input s).spec.flow duration positive.le (probe x) =
      (Real.exp (duration*(bias s x - 1)) : ℂ) • probe x := by
  have hh := lindbladSemigroup_eigenmode _ _ _ (probe_mode s hm x) duration
  rw [←Complex.ofReal_mul,←Complex.ofReal_exp] at hh
  exact hh

omit [DecidableEq W] in
/-- A diamond approximation controls every table character. -/
theorem bias_gap {s u : Fin m → SignCube W} (hm : 0 < m) (x : Finset W)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : finiteDiamondNorm ((input s).spec.flow duration positive.le -
      (input u).spec.flow duration positive.le) ≤ ENNReal.ofReal ε) :
    |bias s x - bias u x| ≤ 8*ε := by
  have hh := Reset.test he h (probe x)
  rw [LinearMap.sub_apply,mode s hm,mode u hm,←sub_smul,←Complex.ofReal_sub,
    Matrix.traceNorm_smul,Complex.norm_real,Real.norm_eq_abs] at hh
  have ha := abs_le.mp (le_of_mul_le_mul_right hh (probe_pos x))
  rcases le_total (bias s x) (bias u x) with h₀ | h₀
  · rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
    linarith only [ha.1,slope (bias_lower s hm x) h₀]
  · rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    linarith only [ha.2,slope (bias_lower u hm x) h₀]

end SegmentPrice

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
