/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Weights
public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.StepSize

@[expose] public section

/-!
# Uniform parameter estimate for the row expansion

A nonnegative second-order remainder controls Eq. (69), independently of
the ratio of Hamiltonian to jump mass. This is a bound on the weight
parameter, before accounting for the Gram defect of the actual state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Decomposition

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

namespace Lists

variable (L : Lists D m q)

theorem bracket {t : ℝ} (ht : 0 ≤ t) :
    1 + 2*(t*L.scale) ≤ (L.rows t).weight ∧
    (L.rows t).weight ≤ (1+t*L.scale)^2 := by
  have he : (L.scale+L.h)/2 ≤ L.scale := by
    rw [scale]
    linarith [L.v_nonneg]
  have hu := mul_le_mul_of_nonneg_left he ht
  have hp := pow_le_pow_left₀
    (mul_nonneg ht (div_nonneg (add_nonneg L.scale_nonneg L.h_nonneg) zero_le_two)) hu 2
  rw [L.weight_eq ht]
  constructor
  · rw [← mul_assoc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · linarith only [hp]

theorem weight_exp {t : ℝ} (ht : 0 ≤ t) :
    (L.rows t).weight ≤ Real.exp (2*(t*L.scale)) := by
  have hx := mul_nonneg ht L.scale_nonneg
  have he := Real.add_one_le_exp (t*L.scale)
  rw [add_comm] at he
  rw [two_mul,Real.exp_add,← sq]
  exact (L.bracket ht).2.trans (pow_le_pow_left₀ (by positivity) he 2)

/-- The additive remainder in Eq. (69) lies between zero and
four times the square of the scaled duration. -/
theorem parameter_remainder {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 / (L.rows t).weight - (1-2*t*L.scale) ∧
    1 / (L.rows t).weight - (1-2*t*L.scale) ≤ 4*(t*L.scale)^2 := by
  let x := t*L.scale
  have hx : 0 ≤ x := mul_nonneg ht L.scale_nonneg
  have hx₂ : 0 ≤ x^2 := sq_nonneg _
  have hx₃ : 0 ≤ x^3 := by positivity
  rw [mul_assoc,sub_nonneg]
  constructor
  · refine le_trans ?_ (one_div_le_one_div_of_le (L.weight_pos ht) (L.bracket ht).2)
    rw [le_div_iff₀ (show 0 < (1+t*L.scale)^2 by change 0 < (1+x)^2; positivity)]
    change (1-2*x)*(1+x)^2 ≤ 1
    linarith only [hx₂,hx₃]
  · rw [sub_le_iff_le_add]
    have hu : 0 < 1+2*x := by positivity
    refine le_trans (one_div_le_one_div_of_le hu (L.bracket ht).1) ?_
    rw [div_le_iff₀ hu]
    change 1 ≤ (4*x^2 + (1-2*x))*(1+2*x)
    linarith only [hx₃]

end Lists

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
