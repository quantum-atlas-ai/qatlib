/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionExpansion
public import Qatlib.Foundations.Operator.Norms.SchattenDiamond.SchattenNorm.IsometricCorners
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Compression to a fixed reset state

We write the system coordinate first and the discarded register
second. The choice of reset basis vector is arbitrary. The effective
Hamiltonian is the diagonal block at that vector.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Reset

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults
open Qatlib.Papers.RepeatedLind23.MainResults.Collision

variable {D E : ℕ}

/-- Joint Hamiltonian register with the system on the left. -/
abbrev Joint (D E : ℕ) := Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ

/-- The reset state is a computational basis projector. -/
def blank (b : Fin E) : Operator E := single b b 1

theorem blank_density (b : Fin E) : IsDensityOperator (blank b) := by
  constructor
  · have h := Matrix.posSemidef_self_mul_conjTranspose (single b b (1:ℂ) : Operator E)
    simpa [blank] using h
  · simp [blank,Matrix.trace]

/-- Append the reset basis state to a vector. -/
def insert (D : ℕ) (b : Fin E) : Matrix (Fin D × Fin E) (Fin D) ℂ :=
  Matrix.of fun x i => if x = (i,b) then 1 else 0

private theorem select_left {I : Type} (b : Fin E)
    (A : Matrix (Fin D × Fin E) I ℂ) (i : Fin D) (j : I) :
    ((insert D b)ᴴ * A) i j = A (i,b) j := by
  simp [insert,Matrix.mul_apply]

private theorem select_right {I : Type} (b : Fin E)
    (A : Matrix I (Fin D × Fin E) ℂ) (i : I) (j : Fin D) :
    (A * (insert D b)) i j = A i (j,b) := by
  simp [insert,Matrix.mul_apply]

theorem insert_isometry (D : ℕ) (b : Fin E) : (insert D b)ᴴ * insert D b = 1 := by
  ext i j
  rw [select_left]
  simp [insert,Matrix.one_apply]

/-- The block indexed by the reset basis state in Eq. (114). -/
def block (b : Fin E) (H : Joint D E) : Operator D :=
  H.submatrix (fun i => (i,b)) (fun i => (i,b))

theorem block_hermitian (b : Fin E) {H : Joint D E} (hH : H.IsHermitian) :
    (block b H).IsHermitian :=
  hH.submatrix _

theorem block_eq (b : Fin E) (H : Joint D E) :
    block b H = (insert D b)ᴴ * H * insert D b := by
  ext i j
  rw [select_right,select_left]
  rfl

/-- Compression has operator norm at most the original norm. Equality
is not required and generally fails. -/
theorem norm_block (b : Fin E) (H : Joint D E) : ‖block b H‖ ≤ ‖H‖ := by
  have hi := Qatlib.Foundations.SchattenDiamond.SchattenNorm.isometry_norm_le
    _ (insert_isometry D b)
  rw [block_eq]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  calc
    _ ≤ 1 * ‖H‖ * 1 := by gcongr
    _ = _ := by ring

end Qatlib.Papers.LindbladSim16.MainResults.Reset
