/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Result

@[expose] public section

/-!
# Gram matrix of an independently prepared dilution column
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

variable {I : Type} [Fintype I] [DecidableEq I] {U : Gate I D}

/-- The prepared control columns retain the full system input. -/
theorem fiber_gram (hu : U ∈ Matrix.unitaryGroup _ ℂ) (z : I) :
    (∑ a, (entry U a z)ᴴ * entry U a z) = 1 := by
  have he : columns (fun a => entry U a z) = U * encodingFiber (I:=Fin D) z := by
    ext ⟨a,i⟩ j
    exact (fiber_action U z (a,i) j).symm
  rw [← columns_gram (fun a => entry U a z),he]
  exact fiber_iso hu z

theorem scaled_gram (hu : U ∈ Matrix.unitaryGroup _ ℂ) (z : I) (c : Bool → ℝ) :
    let K := fun p : I × Bool => (c p.2 : ℂ) • entry U p.1 z
    (columns K)ᴴ * columns K = ((∑ b, c b ^ 2 : ℝ):ℂ) • (1 : Operator D) := by
  intro K
  rw [columns_gram,Fintype.sum_prod_type,Finset.sum_comm,Complex.ofReal_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← fiber_gram hu z,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [K,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul,sq]

/-- The upper bound is independent of the system and register dimensions. -/
theorem scaled_norm (hu : U ∈ Matrix.unitaryGroup _ ℂ) (z : I) (c : Bool → ℝ) :
    ‖columns (fun p : I × Bool => (c p.2 : ℂ) • entry U p.1 z)‖^2 ≤ ∑ b, c b ^ 2 := by
  have he := scaled_gram hu z c
  dsimp only at he
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,he,norm_smul,
    Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (c i))]
  exact mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) l2_norm_one_le

end Qatlib.Papers.LindbladSim16.MainResults.Dilution
