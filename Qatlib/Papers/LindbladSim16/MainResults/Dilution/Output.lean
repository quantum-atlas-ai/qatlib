/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Dilution.Reflection

@[expose] public section

/-!
# Full diamond sensitivity to the prepared column
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Dilution

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

variable {I : Type} [Fintype I] [DecidableEq I] {U V : Gate I D}
  (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : V ∈ Matrix.unitaryGroup _ ℂ)
  (z : I) (ok : I → Bool)

include hu hv in
theorem full_bound
    (h : ‖U * encodingFiber (I:=Fin D) z - V * encodingFiber (I:=Fin D) z‖ ≤ η) :
    ‖full U z ok * encodingFiber (I:=Fin D) z -
      full V z ok * encodingFiber (I:=Fin D) z‖ ≤ 5*η := by
  rw [full,full,amplify,amplify,transport hu,transport hv,Matrix.neg_mul,Matrix.neg_mul,
    Matrix.mul_assoc _ U,Matrix.mul_assoc _ V,neg_sub_neg,norm_sub_rev]
  exact reflected_bound (fiber_iso hu z) (fiber_iso hv z) (indicator_projector D ok) h

/-- The complete two-reflection amplifier and subsequent discard
change by at most ten times the initialized-column distance. -/
theorem output_bound
    (h : ‖U * encodingFiber (I:=Fin D) z - V * encodingFiber (I:=Fin D) z‖ ≤ η) :
    finiteDiamondNorm ((Circuit.output U hu z ok).map - (Circuit.output V hv z ok).map) ≤
      ENNReal.ofReal (10*η) := by
  have hη := (norm_nonneg _).trans h
  have h₀ := IsIsometry.norm_le_one (fiber_iso (full_unitary hu z ok) z)
  have h₁ := IsIsometry.norm_le_one (fiber_iso (full_unitary hv z ok) z)
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (by positivity)).mpr ?_
  intro n X
  let A := full U z ok * encodingFiber (I:=Fin D) z
  let B := full V z ok * encodingFiber (I:=Fin D) z
  refine (discard_error A B X).trans (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg _))
  exact (mul_le_mul (add_le_add h₀ h₁) (full_bound hu hv z ok h)
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end Qatlib.Papers.LindbladSim16.MainResults.Dilution
