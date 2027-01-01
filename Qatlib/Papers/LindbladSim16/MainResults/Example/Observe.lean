/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Example.Dilation

@[expose] public section

/-!
# Unnormalized postselection for both physical circuits

The accepted Kraus matrices come directly from the indicator-zero
columns. The dilation's output environment is discarded as a Kraus label.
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

/-- Standard circuit with the dilation environment initialized to zero. -/
def standardObserved (δ : ℝ) (j : Fin 2) : Operator 2 :=
  Matrix.of fun x y =>
    (standard δ).circuit () (0,0) (((),(0,0)),address (j,x)) (((),(0,0)),address (0,y))

/-- Channel circuit with the purifier left as the Kraus label. -/
def channelObserved (δ : ℝ) (j : Fin 2) : Operator 2 :=
  Matrix.of fun x y => (channel δ).circuit 0 0 ((j,0),x) ((0,0),y)

theorem standard_observed (j : Fin 2) :
    standardObserved δ j = ((standard δ).root:ℂ)⁻¹ • (channel δ).op j := by
  ext x y
  rw [standardObserved,Matrix.of_apply,Rows.success,standard_op,blocks]
  rfl

theorem channel_observed (j : Fin 2) :
    channelObserved δ j = ((channel δ).root:ℂ)⁻¹ • (channel δ).op j := by
  ext x y
  exact (channel δ).success 0 0 j x y

/-- The PREPARE and SELECT products for both paths are unitaries. -/
theorem physical (h : 0 ≤ δ) :
    (standard δ).circuit () (0,0) ∈ Matrix.unitaryGroup _ ℂ ∧
      (channel δ).circuit 0 0 ∈ Matrix.unitaryGroup _ ℂ := by
  constructor
  · exact Rows.circuit_unitary _ _ _ (by rw [standard_weight h]; positivity)
  · exact Rows.circuit_unitary _ _ _ (by rw [weight h]; positivity)

private theorem scalar {K : Fin 2 → Operator 2} (a : ℝ)
    (he : ∀ j, K j = (a:ℂ)⁻¹ • (channel δ).op j) (X : Operator 2) :
    Euler.gain K X = ((1/a^2:ℝ):ℂ) • Euler.gain (channel δ).op X := by
  rw [Euler.gain_apply,Euler.gain_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [he,Matrix.conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,←sq,inv_pow,one_div,
    Complex.ofReal_inv,Complex.ofReal_pow]

/-- Success probability of the Stinespring method. -/
def conventional (δ : ℝ) := 1/(1+Real.sqrt δ)^2

/-- Success probability of the two-row method. -/
def direct (δ : ℝ) := 1/(1+δ)

theorem standard_post (h : 0 ≤ δ) (X : Operator 2) :
    Euler.gain (standardObserved δ) X =
      (conventional δ:ℂ) • Euler.gain (channel δ).op X := by
  rw [scalar _ standard_observed,Rows.root_sq,standard_weight h,conventional]

theorem channel_post (h : 0 ≤ δ) (X : Operator 2) :
    Euler.gain (channelObserved δ) X =
      (direct δ:ℂ) • Euler.gain (channel δ).op X := by
  rw [scalar _ channel_observed,Rows.root_sq,weight h,direct]

end Qatlib.Papers.LindbladSim16.MainResults.Example
