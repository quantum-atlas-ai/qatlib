/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Example.Threshold

@[expose] public section

/-!
# Short-time coefficients and the vanishing simulation interval

These quantitative estimates apply down to arbitrarily small positive
physical step lengths, with no asymptotic choice of a time grid.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Example

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {δ t : ℝ}

theorem decay_remainder (h : 0 ≤ t) : 0 ≤ t-decay t ∧ t-decay t ≤ t^2 := by
  have he : Real.exp (-t) ≤ 1/(1+t) := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith only [Real.add_one_le_exp t])
  have hu : 1/(1+t) ≤ 1-t+t^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg h (sq_nonneg t)]
  rw [decay]
  exact ⟨by linarith only [Real.add_one_le_exp (-t)],by linarith only [he,hu]⟩

/-- The first-order coefficient approximations on page 6 have a
common nonnegative error bounded by t²/8. -/
theorem coefficients (h : 0 ≤ t) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ t^2/8 ∧
      alpha (decay t) 0 0 = 1-t/4+e ∧ alpha (decay t) 0 1 = t/4-e := by
  have he := decay_remainder (show 0 ≤ t/2 by positivity)
  refine ⟨(t/2-decay (t/2))/2,div_nonneg he.1 zero_le_two,by linarith only [he.2],?_⟩
  simp [alpha,amplitude]
  rw [decay]
  rw [neg_div]
  constructor <;> ring

theorem HalfFailure.unique {K : Fin 2 → Operator 2} {m n : ℕ}
    (hm : HalfFailure K m) (hn : HalfFailure K n) : m = n := by
  have ha := hm _ (Reset.blank_density 0)
  have hb := hn _ (Reset.blank_density 0)
  exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge hb.1) (ha.2 _ h))
    (le_of_not_gt fun h => (not_lt_of_ge ha.1) (hb.2 _ h))

/-- Every first half-failure time in the dilation approach gives less
than any prescribed positive physical duration at sufficiently small t. -/
theorem vanishing {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t < b →
      ∀ n : ℕ, HalfFailure (standardObserved (decay t)) n → n*t < a := by
  refine ⟨min 1 ((a/8)^2),by positivity,?_⟩
  intro t ht hb n hn
  obtain ⟨m,hm,_,_,hu⟩ := standard_time ht (lt_min_iff.mp hb).1.le
  rw [hn.unique hm]
  have he := (Real.sqrt_lt (by positivity) (show 0 ≤ a/8 by positivity)).mpr (lt_min_iff.mp hb).2
  linarith only [he,hu]

end Qatlib.Papers.LindbladSim16.MainResults.Example
