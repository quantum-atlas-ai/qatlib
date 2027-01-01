/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.AcceptedGram
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Solving both residual equations as columns of the same unitary

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}


namespace Indication

/-- The scalar multiplying a residual in the two displayed equations. -/
def root : ℂ := Real.sqrt 3

theorem root_sq : root * root = 3 := by
  rw [root,←sq,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem root_ne : root ≠ 0 := by
  unfold root
  positivity

/-- The unique output residual defined by Equation (83). -/
def leftover (Y Z : Matrix H I ℂ) := root⁻¹ • ((2 : ℂ) • Y - Z)

/-- The unique preimage in Equation (85), without renormalization. -/
def companion (U : Matrix H H ℂ) (V Z : Matrix H I ℂ) :=
  Uᴴ * leftover Z (U * V)

omit [DecidableEq H] [DecidableEq I] [Fintype I] [Fintype H] in
theorem clear (Y Z : Matrix H I ℂ) :
    root • leftover Y Z = (2:ℂ) • Y - Z := smul_inv_smul₀ root_ne _

/-- Both residuals solve the original linear equations and the rejected part
vanishes when projected onto the good indicator labels. -/
theorem equations (h : Prepared U V Z P) :
    let B := leftover (U*V) Z
    let W := companion U V Z
    U * V = (1/2:ℂ) • Z + (root/2) • B ∧ P * B = 0 ∧
    U * W = (root/2) • Z - (1/2:ℂ) • B := by
  dsimp only
  constructor
  · have he := clear (U*V) Z
    rw [show root/2 = (1/2:ℂ)*root by ring,mul_smul,he]
    module
  constructor
  · rw [leftover,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,h.half,supported h]
    module
  · rw [companion,←Matrix.mul_assoc,show U*Uᴴ = 1 from h.unitary.2,Matrix.one_mul]
    apply smul_right_injective _ root_ne
    dsimp only
    rw [clear,smul_sub,smul_smul,smul_comm root (1/2:ℂ),clear,←mul_div_assoc,root_sq]
    module

/-- There is no alternative choice of normalized residuals if these unique ones fail
to have unit norm. -/
theorem unique (h : Prepared U V Z P) (B W : Matrix H I ℂ)
    (hb : U * V = (1/2:ℂ) • Z + (root/2) • B)
    (hw : U * W = (root/2) • Z - (1/2:ℂ) • B) :
    B = leftover (U * V) Z ∧ W = companion U V Z := by
  have hp := equations h
  have he := hb.symm.trans hp.1
  have eq := smul_right_injective _ (div_ne_zero root_ne (by norm_num : (2:ℂ) ≠ 0))
    (add_left_cancel he)
  subst B
  refine ⟨rfl,?_⟩
  have hu := congrArg (fun M => Uᴴ * M) (hw.trans hp.2.2.symm)
  simpa only [←Matrix.mul_assoc,show Uᴴ*U = 1 from h.unitary.1,Matrix.one_mul] using hu

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
