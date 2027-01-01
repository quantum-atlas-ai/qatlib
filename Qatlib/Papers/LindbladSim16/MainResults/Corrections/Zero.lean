/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Labels
import Mathlib.Tactic.Module

@[expose] public section

/-!
# A completely positive zero map defeats the normalized remainder

The identity and its negative have equal nonnegative coefficients. Their
sum vanishes even though the total squared mass is one. The actual
controlled circuit is unitary and has no successful component.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Corrections

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler

/-- A single row (I + (−I))/2 with two unitary gates. -/
def cancelling : Rows 2 Unit Bool where
  coeff _ _ := 1/2
  gate _ a := if a then -(1 : Operator 2) else 1
  unitary _ a := by
    cases a <;> simp [Matrix.mem_unitaryGroup_iff]

theorem cancelling_row (j : Unit) : cancelling.op j = 0 := by
  simp [Rows.op,cancelling]

theorem cancelling_weight : cancelling.weight = 1 := by
  norm_num [Rows.weight,Rows.mass,cancelling,Fintype.sum_bool,
    Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass,norm_div]

theorem cancelling_cp :
    MatrixMap.IsCompletelyPositive (MatrixMap.of_kraus cancelling.op cancelling.op) :=
  MatrixMap.of_kraus_CP _

theorem cancelling_input :
    cancelling.circuit () false *ᵥ Qatlib.Foundations.PureStateMath.Ket (((),false),0) ≠ 0 := by
  let U := cancelling.circuit () false
  have hu := cancelling.circuit_unitary () false
    (show 0 < cancelling.weight by rw [cancelling_weight]; norm_num)
  have he : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hu)
  intro h
  have hh := congrArg (fun v => Uᴴ *ᵥ v) h
  change Uᴴ *ᵥ (U *ᵥ _) = _ at hh
  rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  have hz := congrFun hh (((),false),0)
  simp [Qatlib.Foundations.PureStateMath.Ket] at hz

/-- At p=1 the unprojected statement of Eq. (29) fails for every
possible remainder vector, even without a normalization requirement. -/
theorem equation29_false (v : QState ((Unit × Bool) × Fin 2)) :
    cancelling.circuit () false *ᵥ Qatlib.Foundations.PureStateMath.Ket (((),false),0) ≠
      (Real.sqrt (1/cancelling.weight) : ℂ) •
        (columns (cancelling.padded false) *ᵥ Qatlib.Foundations.PureStateMath.Ket (0:Fin 2)) +
      (Real.sqrt (1-1/cancelling.weight) : ℂ) • v := by
  have hz : columns (cancelling.padded false) = 0 := by
    ext ⟨⟨j,a⟩,x⟩ y
    simp [columns,Rows.padded,cancelling_row]
  rw [hz,Matrix.zero_mulVec,smul_zero,zero_add,cancelling_weight,div_one,sub_self,
    Real.sqrt_zero,Complex.ofReal_zero,zero_smul]
  exact cancelling_input

end Qatlib.Papers.LindbladSim16.MainResults.Corrections
