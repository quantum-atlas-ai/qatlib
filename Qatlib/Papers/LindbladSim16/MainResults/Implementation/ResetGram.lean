/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetNorm
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The squared off-diagonal action on the specified ancillary input

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}


namespace ResetExample

/-- Initialize the three-level register in the basis state required by the lemma. -/
abbrev seed := insert 2 (0 : Fin 3)

/-- The part with unequal ancillary labels is Hermitian. -/
theorem symmetric : offᴴ = off := by
  rw [off,conjTranspose_add,hermitian.eq,conjTranspose_smul,conjTranspose_one]
  norm_num

/-- A two-term relation giving all powers of the off-diagonal part. -/
theorem square_off :
    off * off = (8/9:ℂ) • (1 : Joint 2 3) + (2/3:ℂ) • off := by
  rw [off,add_mul,mul_add,square,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul]
  module

/-- Fourth power, evaluated before compressing to the input register. -/
theorem fourth :
    (off^2)ᴴ * off^2 = (32/27:ℂ) • (1 : Joint 2 3) + (40/27:ℂ) • off := by
  rw [sq,conjTranspose_mul,symmetric,square_off]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,square_off]
  module

/-- The off-diagonal operator has zero compression, as used in (116). -/
theorem corner_zero : seedᴴ * off * seed = 0 := by
  rw [←block_eq]
  ext i j
  change off (i,0) (j,0) = 0
  rw [off_entries,ite_eq_left rfl]

/-- The first two nonconstant powers have different squared column norms. -/
theorem weights :
    (off * seed)ᴴ * (off * seed) = (8/9 : ℂ) • (1 : Operator 2) ∧
    (off^2 * seed)ᴴ * (off^2 * seed) = (32/27 : ℂ) • (1 : Operator 2) := by
  have h : seedᴴ * seed = 1 := insert_isometry _ _
  have gram (A : Joint 2 3) : (A*seed)ᴴ * (A*seed) = seedᴴ * (Aᴴ*A) * seed := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [gram off,gram (off^2),fourth,symmetric,square_off]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    h,corner_zero,smul_zero,add_zero,and_self]

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
