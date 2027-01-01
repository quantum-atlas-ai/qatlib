/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Reflections
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Acceptance
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Continuity

@[expose] public section

/-!
# From the Gram defect to the unconditional channel

No postselection is used in the amplified channel. The state-vector and
channel estimates use the same operator-norm defect.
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

theorem amplification_error {U P : Matrix H H ℂ} {V Z : Matrix H I ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : IsIsometry V)
    (hp : IsOrthogonalProjector P) (h : P * (U * V) = (1/2 : ℂ) • Z) :
    ‖amplify U V P * V - Z‖ ≤ ‖Zᴴ * Z - 1‖ := by
  rw [amplify_columns hu hv hp h,add_sub_cancel_left,norm_sub_rev (Zᴴ * Z)]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (l2_norm_unitary_le_one hu)
    (IsIsometry.norm_le_one hv) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- Euclidean norm estimate of Lemma 2, including the dependence on
the norm of an arbitrary input. -/
theorem vector_error {U P : Matrix H H ℂ} {V Z : Matrix H I ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : IsIsometry V)
    (hp : IsOrthogonalProjector P) (h : P * (U * V) = (1/2 : ℂ) • Z)
    (x : QState I) :
    ‖toEuclidean_fromVec (amplify U V P *ᵥ (V *ᵥ x) - Z *ᵥ x)‖ ≤
      ‖Zᴴ * Z - 1‖ * ‖toEuclidean_fromVec x‖ := by
  rw [Matrix.mulVec_mulVec,← Matrix.sub_mulVec]
  exact (l2_norm_mulVec_fromVec_le _ _).trans
    (mul_le_mul_of_nonneg_right (amplification_error hu hv hp h) (norm_nonneg _))

variable [Fintype A] [DecidableEq A]

/-- The unitary using different input and success subspaces. -/
def full (U : Gate A D) (z : A) (ok : A → Bool) : Gate A D :=
  amplify U (encodingFiber (I := Fin D) z) (indicator D ok)

theorem full_unitary {U : Gate A D} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (z : A) (ok : A → Bool) : full U z ok ∈ Matrix.unitaryGroup _ ℂ :=
  amplify_unitary hu (encodingFiber_isIsometry _) (indicator_projector _ _)

/-- The simulated channel initializes a fixed basis state, applies
the complete amplification unitary and traces out all auxiliaries. -/
def output (U : Gate A D) (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (z : A) (ok : A → Bool) : QuantumChannel D D :=
  reduced _ (fiber_iso (full_unitary hu z ok) z)

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
