/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Lemma
public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Damping

@[expose] public section

/-!
# The two Kraus rows for amplitude damping

These are the signed permutations and nonnegative coefficients on page 6.
The row label is the purifier and the column label selects the gate.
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

/-- The two rows of weights before normalization. -/
def alpha (δ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![(1+Real.sqrt (1-δ))/2,(1-Real.sqrt (1-δ))/2],
    ![Real.sqrt δ/2,Real.sqrt δ/2]]

theorem alpha_nonneg (h : 0 ≤ δ) (j a : Fin 2) : 0 ≤ alpha δ j a := by
  have hu : Real.sqrt (1-δ) ≤ 1 :=
    (Real.sqrt_le_sqrt (show 1-δ ≤ 1 by linarith only [h])).trans_eq Real.sqrt_one
  fin_cases j <;> fin_cases a <;> simp [alpha] <;> positivity

/-- I and Z on row zero, X and iY on row one. -/
def qubitGate : Fin 2 → Fin 2 → Operator 2 :=
  ![![1,!![1,0;0,-1]],![!![0,1;1,0],!![0,1;-1,0]]]

theorem qubitGate_unitary (j a : Fin 2) :
    qubitGate j a ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change _ * (qubitGate j a)ᴴ = 1
  ext x y
  fin_cases j <;> fin_cases a <;> fin_cases x <;> fin_cases y <;>
    norm_num [qubitGate,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two]

/-- The two-row circuit of the channel construction. -/
def channel (δ : ℝ) : Rows 2 (Fin 2) (Fin 2) :=
  ⟨fun j a => (alpha δ j a:ℂ),qubitGate,qubitGate_unitary⟩

theorem first :
    (channel δ).op 0 = !![1,0;0,(Real.sqrt (1-δ):ℂ)] := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [Rows.op,channel,alpha,qubitGate,Fin.sum_univ_two] <;> ring

theorem second :
    (channel δ).op 1 = !![0,(Real.sqrt δ:ℂ);0,0] := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [Rows.op,channel,alpha,qubitGate,Fin.sum_univ_two]

theorem mass (h : 0 ≤ δ) (j : Fin 2) :
    (channel δ).mass j = if j = 0 then 1 else Real.sqrt δ := by
  simp only [Rows.mass,channel,coefficientMass,Complex.norm_of_nonneg (alpha_nonneg h _ _)]
  fin_cases j <;> simp [Fin.sum_univ_two,alpha]; ring

theorem weight (h : 0 ≤ δ) : (channel δ).weight = 1 + δ := by
  simp [Rows.weight,Fin.sum_univ_two,mass h,Real.sq_sqrt h]

theorem lost_sq (h : 0 ≤ δ) : (Real.sqrt δ:ℂ)^2 = δ := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt h]

theorem retained_sq (h : δ ≤ 1) : (Real.sqrt (1-δ):ℂ)^2 = 1-δ := by
  rw [lost_sq (sub_nonneg.mpr h),Complex.ofReal_sub,Complex.ofReal_one]

/-- The Kraus effect is exactly the identity, including both endpoints. -/
theorem complete (h : 0 ≤ δ) (h' : δ ≤ 1) :
    ∑ j, ((channel δ).op j)ᴴ * (channel δ).op j = 1 := by
  rw [Fin.sum_univ_two,first,second]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,←sq,lost_sq h,retained_sq h']

end Qatlib.Papers.LindbladSim16.MainResults.Example
