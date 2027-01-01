/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Example.Repeated
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite bounds for both success expansions

The positive remainders are bounded on the full probability interval.
The small-time estimates use only 0 ≤ t ≤ 1.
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

private theorem first_remainder (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    x^2/2 ≤ 1/(1+x)^2 - (1-2*x) ∧
      1/(1+x)^2 - (1-2*x) ≤ 5*x^2 := by
  have he : 1/(1+x)^2 - (1-2*x) = (3+2*x)*x^2/(1+x)^2 := by
    field_simp
    ring
  have ha : 1 ≤ (1+x)^2 := one_le_pow₀ (by linarith)
  have hb : (1+x)^2 ≤ 4 := (pow_le_pow_left₀ (by positivity)
    (show 1+x ≤ 2 by linarith) 2).trans_eq (by norm_num)
  rw [he,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg x),mul_nonneg hx (sq_nonneg x),
      sq_nonneg x]
  · linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg x),
      mul_le_mul_of_nonneg_right hu (sq_nonneg x)]

/-- The Θ(δ) and Θ(δ²) terms on pages 6 and 7 with explicit constants. -/
theorem remainders (h : 0 ≤ δ) (h' : δ ≤ 1) :
    (δ/2 ≤ conventional δ - (1-2*Real.sqrt δ) ∧
      conventional δ - (1-2*Real.sqrt δ) ≤ 5*δ) ∧
    (δ^2/2 ≤ direct δ - (1-δ) ∧ direct δ - (1-δ) ≤ δ^2) := by
  have ha := first_remainder _ (Real.sqrt_nonneg δ) (Real.sqrt_le_one.mpr h')
  rw [Real.sq_sqrt h] at ha
  refine ⟨ha,?_⟩
  have he : direct δ - (1-δ) = δ^2/(1+δ) := by
    rw [direct]
    field_simp
    ring
  rw [he,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg δ)]
  · linarith only [mul_nonneg h (sq_nonneg δ)]

/-- Linear comparison of the probability of decay with physical time. -/
theorem time_window (h : 0 ≤ t) (h' : t ≤ 1) :
    t/2 ≤ decay t ∧ decay t ≤ t := by
  rw [decay]
  constructor
  · have he : Real.exp (-t) ≤ 1/(1+t) := by
      rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith only [Real.add_one_le_exp t])
    have hu : 1/(1+t) ≤ 1-t/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h' h]
    linarith only [he,hu]
  · linarith only [Real.add_one_le_exp (-t)]

private theorem quotient_bounds (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    x/2 ≤ 1-1/(1+x) ∧ 1-1/(1+x) ≤ x := by
  have he : 1-1/(1+x) = x/(1+x) := by field_simp; ring
  rw [he,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu hx]
  · linarith only [sq_nonneg x]

/-- Failure probabilities for the two physical step lengths. -/
theorem failure (h : 0 ≤ t) (h' : t ≤ 1) :
    (Real.sqrt t/4 ≤ 1-conventional (decay t) ∧
      1-conventional (decay t) ≤ 2*Real.sqrt t) ∧
    (t/4 ≤ 1-direct (decay t) ∧ 1-direct (decay t) ≤ t) := by
  have ha := decay_nonneg h
  have hb := (decay_lt t).le
  have hw := time_window h h'
  have hf := quotient_bounds _ ha hb
  have hi : Real.sqrt t/2 ≤ Real.sqrt (decay t) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,Real.sq_sqrt h]
    linarith only [hw.1,h]
  have hj := Real.sqrt_le_sqrt hw.2
  have hk := quotient_bounds _ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hb)
  have hl : conventional (decay t) ≤ 1/(1+Real.sqrt (decay t)) := by
    rw [conventional]
    exact one_div_le_one_div_of_le (by positivity)
      (le_self_pow₀ (by simp) (by decide))
  have hm := (remainders ha hb).1.1
  unfold direct
  exact ⟨⟨by linarith only [hi,hk.1,hl],by linarith only [hm,hj,ha]⟩,
    ⟨by linarith only [hw.1,hf.1],hf.2.trans hw.2⟩⟩

end Qatlib.Papers.LindbladSim16.MainResults.Example
