/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagBlock
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact operator norm after adding an identity sector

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
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.Execution.WorkspaceCP

namespace Padding

/-- The block inclusion preserves spectral norm even for nonnormal matrices. -/
theorem sector_norm (b : Fin 2) (A : Operator D) : ‖sector b A‖ = ‖A‖ := by
  have h := IsIsometry.norm_le_one (isometry D b)
  have ha : ‖(leg D b)ᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using h
  refine le_antisymm ?_ ?_
  · exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)))
  · have he := compress_norm_le (isometry D b) (isometry D b) (sector b A)
    change ‖(leg D b)ᴴ * sector b A * leg D b‖ ≤ _ at he
    rwa [extract] at he

/-- No coupling between the physical block and the identity on the unused block. -/
def pad (A : Operator D) := sector 0 A + sector 1 (1 : Operator D)

/-- Taking adjoints also preserves the identity sector. -/
theorem pad_adjoint (A : Operator D) : (pad A)ᴴ = pad Aᴴ := by
  rw [pad,conjTranspose_add,adjoint,adjoint,conjTranspose_one,pad]

/-- The enlarged operator has norm precisely the larger of one and the old norm. -/
theorem pad_norm (hD : 0 < D) (A : Operator D) : ‖pad A‖ = max ‖A‖ 1 := by
  let _ : NeZero D := ⟨hD.ne'⟩
  have hB : IsSelfAdjoint (sector 0 (Aᴴ * A)) := by
    change (sector 0 (Aᴴ * A))ᴴ = _
    rw [adjoint,conjTranspose_mul,conjTranspose_conjTranspose]
  have hI : IsSelfAdjoint (sector 1 (1 : Operator D)) := by
    change (sector 1 (1 : Operator D))ᴴ = _
    rw [adjoint,conjTranspose_one]
  apply (sq_eq_sq₀ (norm_nonneg _) (le_max_of_le_right zero_le_one)).mp
  rw [sq,←Matrix.l2_opNorm_conjTranspose_mul_self,pad_adjoint,pad,pad,
    add_mul,mul_add,mul_add,cross (by decide : (0 : Fin 2) ≠ 1),
    cross (by decide : (1 : Fin 2) ≠ 0),zero_add,add_zero,sector_mul,sector_mul,one_mul,
    hB.norm_add_eq_max hI (cross (by decide : (0 : Fin 2) ≠ 1) _ _),
    sector_norm,sector_norm,Matrix.l2_opNorm_conjTranspose_mul_self,norm_one]
  rcases le_total ‖A‖ 1 with h | h
  · rw [max_eq_right h,max_eq_right ((mul_le_of_le_one_left (norm_nonneg _) h).trans h),one_pow]
  · rw [max_eq_left h,max_eq_left (one_le_mul_of_one_le_of_one_le h h),sq]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
