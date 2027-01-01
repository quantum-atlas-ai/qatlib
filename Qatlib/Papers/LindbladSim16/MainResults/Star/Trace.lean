/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Evolution

@[expose] public section

/-!
# Tracing the ancilla before or after the system-only gate

This identifies the exact ordering shown in Figure 1 with the joint
unitary implementation used in the norm estimates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

theorem slice_energy (M : Operator D) (V : Col D m) (e : Env m) :
    slice (system m M * V) e = M * slice V e := by
  ext i j
  rw [slice,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [system,Matrix.one_apply,slice,Matrix.mul_apply]

theorem trace_energy (M : Operator D) (V : Col D m) (X : Operator D) :
    discard (system m M * V) X = M * discard V X * Mᴴ := by
  rw [discard_apply,discard_apply,←columns_slice (system m M * V),columns_reduce,
    ←columns_slice V,columns_reduce,Matrix.mul_sum,Matrix.sum_mul,columns_slice]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [slice_energy,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The channel depicted in Figure 1, discarding the m+1 levels
immediately after the J interaction. -/
theorem figure (S : Spec D m) (t : ℝ) (X : Operator D) :
    (channel S t).map X = energy S t *
      (interaction S t * ((Matrix.single none none 1 : Matrix (Env m) (Env m) ℂ) ⊗ₖ X) *
        (interaction S t)ᴴ).traceLeft * (energy S t)ᴴ := by
  change discard (actual S t) X = _
  rw [actual,joint,Matrix.mul_assoc,trace_energy,discard_apply,←seeded,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Qatlib.Papers.LindbladSim16.MainResults.Star
