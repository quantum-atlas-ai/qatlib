/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SymmetryAdv10.MainResults.BlockNorm
public import Qatlib.Papers.SymmetryAdv10.MainResults.ProjectorAudit

@[expose] public section


/-! # Genuine complex, empty-block and original model-boundary regressions -/

set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace QatlibTests.Papers.SymmetryAdv10.BlockRows
open Qatlib.Papers.SymmetryAdv10.MainResults

/-- Unequal actual block dimensions retain a non-real diagonal coefficient. -/
def blocks (i : Fin 2) : Matrix (Fin (i.val+1)) (Fin (i.val+1)) ℂ :=
  Matrix.diagonal (fun _ => if i=0 then 3 else 4*Complex.I)

/-- Actual one- and two-dimensional complex blocks have maximum norm four. -/
theorem unequalNorm : ‖BlockAudit.blockDiagSigma (fun i : Fin 2 => Fin (i.val+1)) blocks‖=4 := by
  rw [BlockNorm.wholeOriginal]
  have hr : (Set.range fun i : Fin 2 => ‖blocks i‖)=({3,4} : Set ℝ) := by
    ext v
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      have hi : i=0 ∨ i=1 := by omega
      rcases hi with rfl|rfl <;> norm_num [blocks,Matrix.l2_opNorm_diagonal]
    · rintro (rfl|rfl)
      · exact ⟨0,by norm_num [blocks,Matrix.l2_opNorm_diagonal]⟩
      · exact ⟨1,by norm_num [blocks,Matrix.l2_opNorm_diagonal]⟩
  rw [hr]
  norm_num [csSup_pair]

/-- The historical full target also covers an empty block index. -/
theorem emptyIndex :
    ‖BlockAudit.blockDiagSigma (fun _ : Fin 0 => Fin 1) (fun _ => 1)‖=0 := by
  rw [BlockNorm.wholeOriginal,Set.range_eq_empty,Real.sSup_empty]

/-- A nonempty block index with empty component spaces has norm zero. -/
theorem emptySpaces :
    ‖BlockAudit.blockDiagSigma (fun _ : Fin 2 => Fin 0) (fun _ => 0)‖=0 := by
  rw [BlockNorm.wholeOriginal]
  simp

/-- The normalized PSD countermodel violates the claimed conclusion at a satisfied premise. -/
theorem psdBoundary :
    ProjectorAudit.unitProblem.badOverlap ProjectorAudit.halfBad>(1/4 : ℝ) := by
  rw [ProjectorAudit.halfOverlap]
  norm_num

end QatlibTests.Papers.SymmetryAdv10.BlockRows
