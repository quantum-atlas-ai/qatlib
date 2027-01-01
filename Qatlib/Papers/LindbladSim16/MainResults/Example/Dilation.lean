/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Example.Kraus

@[expose] public section

/-!
# The four signed permutation gates in the standard dilation

Basis order is 00, 01, 10, 11. Fixing the first input register
means reading columns 00, 01 with the environment initialized to zero.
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

/-- Four terms of the displayed Stinespring decomposition on page 6. -/
def twoGate (a : Fin 2 × Fin 2) : Operator 4 :=
  (![![ (1 : Operator 4),!![1,0,0,0;0,-1,0,0;0,0,-1,0;0,0,0,1] ],
    ![!![0,0,0,-1;0,0,-1,0;0,1,0,0;1,0,0,0],!![0,0,0,1;0,0,-1,0;0,1,0,0;-1,0,0,0]]] :
      Fin 2 → Fin 2 → Operator 4) a.1 a.2

theorem twoGate_unitary (a : Fin 2 × Fin 2) :
    twoGate a ∈ Matrix.unitaryGroup _ ℂ := by
  rcases a with ⟨i,j⟩
  rw [Matrix.mem_unitaryGroup_iff]
  change _ * (twoGate (i,j))ᴴ = 1
  ext x y
  rw [Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    norm_num [twoGate,Matrix.one_apply]

/-- One row on a four-dimensional system gives the standard LCU. -/
def standard (δ : ℝ) : Rows 4 Unit (Fin 2 × Fin 2) :=
  ⟨fun _ a => (alpha δ a.1 a.2:ℂ),fun _ => twoGate,fun _ => twoGate_unitary⟩

theorem standard_weight (h : 0 ≤ δ) : (standard δ).weight = (1 + Real.sqrt δ)^2 := by
  have he (j : Fin 2) :
      ∑ a : Fin 2, ‖(alpha δ j a:ℂ)‖ = if j = 0 then 1 else Real.sqrt δ :=
    mass h j
  simp only [Rows.weight,Rows.mass,standard,coefficientMass,Fintype.sum_prod_type,he]
  simp [Fin.sum_univ_two]

/-- Rotation of the one-excitation subspace. -/
def dilation (δ : ℝ) : Operator 4 :=
  !![1,0,0,0;0,(Real.sqrt (1-δ):ℂ),-(Real.sqrt δ:ℂ),0;
    0,(Real.sqrt δ:ℂ),(Real.sqrt (1-δ):ℂ),0;0,0,0,1]

theorem standard_op : (standard δ).op () = dilation δ := by
  rw [Rows.op,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [standard,alpha,twoGate,dilation] <;> ring

theorem dilation_unitary (h : 0 ≤ δ) (h' : δ ≤ 1) :
    dilation δ ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change _ * (dilation δ)ᴴ = 1
  ext x y
  rw [Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases x <;> fin_cases y <;>
    simp [dilation,←sq,lost_sq h,retained_sq h'] <;> ring

/-- Computational basis of environment and system. -/
def address : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun a := (![![0,1],![2,3]] : Fin 2 → Fin 2 → Fin 4) a.1 a.2
  invFun := ![(0,0),(0,1),(1,0),(1,1)]
  left_inv a := by rcases a with ⟨i,j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv a := by fin_cases a <;> rfl

/-- In the initially blank environmental columns the blocks of the
unitary are exactly the two physical Kraus operators. -/
theorem blocks (j x y : Fin 2) :
    dilation δ (address (j,x)) (address (0,y)) = (channel δ).op j x y := by
  fin_cases j <;> fin_cases x <;> fin_cases y <;>
    simp [address,dilation,first,second]

end Qatlib.Papers.LindbladSim16.MainResults.Example
