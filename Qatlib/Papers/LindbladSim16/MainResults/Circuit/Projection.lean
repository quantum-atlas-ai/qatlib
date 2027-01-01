/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Perpendicular

@[expose] public section

/-!
# Uniform projection bound for Lemma 3

The norm here is Euclidean. The estimate uses the actual Gram defect,
without a spectral comparison assumption or normalization of the other
component.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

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

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Eq. (94) with an explicit constant and arbitrary input norm. -/
theorem perpendicular_bound {U P : Matrix H H ℂ} {V Z : Matrix H I ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : IsIsometry V) (hp : IsOrthogonalProjector P)
    (h : P * (U * V) = (1/2 : ℂ) • Z) (x : QState I) (b w : QState H)
    (h₁ : U *ᵥ (V *ᵥ x) =
      (1/2 : ℂ) • (Z *ᵥ x) + ((Real.sqrt 3 : ℂ)/2) • b)
    (h₂ : U *ᵥ w =
      ((Real.sqrt 3 : ℂ)/2) • (Z *ᵥ x) - (1/2 : ℂ) • b) :
    Real.sqrt 3 * ‖toEuclidean_fromVec ((rangeProjector V) *ᵥ w)‖ ≤
      ‖Zᴴ * Z - 1‖ * ‖toEuclidean_fromVec x‖ := by
  have he := perpendicular hu hv hp h x b w h₁ h₂
  have hs (v : QState H) : Real.sqrt 3 * ‖toEuclidean_fromVec v‖ =
      ‖toEuclidean_fromVec ((Real.sqrt 3 : ℂ) • v)‖ := by
    change _ = ‖(Real.sqrt 3 : ℂ) • toEuclidean_fromVec v‖
    rw [norm_smul,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hs,he]
  refine ((l2_norm_mulVec_fromVec_le V _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (IsIsometry.norm_le_one hv))).trans ?_
  exact l2_norm_mulVec_fromVec_le _ _

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
