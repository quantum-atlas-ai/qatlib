/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Qatlib.Concepts.Execution.Programs.Execution.WorkspaceCP.ProjectedUnitaryEncoding

@[expose] public section

/-!
# Tensor products of rectangular compressions

Input and output frame widths need not coincide. The product order keeps each system
next to its workspace. Changing this order requires both row and column permutations.
-/

open scoped Matrix Kronecker
open Qatlib.Concepts.Execution.WorkspaceCP

namespace Qatlib.Concepts.BlockEncoding.Compression

variable {H K I J O P : Type*} [Fintype H] [Fintype K]

/-- Product frames compress a tensor product factor by factor. -/
theorem compress_tensor (U : Matrix H H ℂ) (V : Matrix K K ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) (L' : Matrix K P ℂ) (R' : Matrix K J ℂ) :
    compress (L ⊗ₖ L') (U ⊗ₖ V) (R ⊗ₖ R') =
      compress L U R ⊗ₖ compress L' V R' := by
  simp only [compress, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

/-- Swap the input and output product factors using their respective index equivalences. -/
theorem compress_swapped (U : Matrix H H ℂ) (V : Matrix K K ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) (L' : Matrix K P ℂ) (R' : Matrix K J ℂ) :
    Matrix.reindex (Equiv.prodComm O P) (Equiv.prodComm I J)
      (compress (L ⊗ₖ L') (U ⊗ₖ V) (R ⊗ₖ R')) =
      compress L' V R' ⊗ₖ compress L U R := by
  rw [compress_tensor]
  ext ⟨p, o⟩ ⟨j, i⟩
  simp [Matrix.reindex_apply, mul_comm]

end Qatlib.Concepts.BlockEncoding.Compression
