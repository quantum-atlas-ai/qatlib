/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# From an entry sum to a determinant test

[DoernThierauf2009], Theorems 3.2 and 4.1
([author manuscript](https://image.informatik.htw-aalen.de/~thierauf/Papers/quant-det.pdf)).
Starting from the two input layers of Theorem 3.2, we close the graph
through an extra endpoint and insert a fixed weighted edge for the threshold.
Schur elimination gives the direct reduction from the entry sum to singularity
on this graph. Theorem 4.1 uses a separate five-column composition to reduce
a matrix-power entry to the determinant and to an inverse entry.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.DetQuery09

variable {R L J : Type*} [CommRing R] [Fintype L] [Fintype J]
  [DecidableEq L] [DecidableEq J]

/-- The sum of the edge weights between the two input layers. -/
def inputWeight (x : Matrix L J R) : R :=
  ∑ i, ∑ j, x i j

/-- The internal vertex block. Each vertex has a loop, and x gives the forward edges. -/
def internalBlock (x : Matrix L J R) : Matrix (L ⊕ J) (L ⊕ J) R :=
  Matrix.fromBlocks 1 x 0 1

/-- Only the source, endpoint 0, has outgoing edges to the left layer. -/
def sourceEdges : Matrix (Fin 3) (L ⊕ J) R :=
  Matrix.of fun i v => v.elim (fun _ => if i = 0 then 1 else 0) (fun _ => 0)

/-- Only endpoint 1 receives edges from the right layer. -/
def terminalEdges : Matrix (L ⊕ J) (Fin 3) R :=
  Matrix.of fun v j => v.elim (fun _ => 0) (fun _ => if j = 1 then 1 else 0)

/-- The three non-input vertices are the source, the penultimate vertex and the sink.
The sink returns to the source. The fixed negative edge accounts for the threshold. -/
def endpointBlock (threshold : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -threshold, 0; 0, 1, 1; 1, 0, 0]

/-- The closed layered graph, with all variable entries in the left-to-right block. -/
def determinantInstance (x : Matrix L J R) (threshold : R) :
    Matrix (Fin 3 ⊕ (L ⊕ J)) (Fin 3 ⊕ (L ⊕ J)) R :=
  Matrix.fromBlocks (endpointBlock threshold) sourceEdges terminalEdges (internalBlock x)

/-- The internal elimination matrix is obtained by negating the forward edge block. -/
theorem internal_block_mul_neg (x : Matrix L J R) :
    internalBlock x * internalBlock (-x) = 1 := by
  simp [internalBlock, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- The opposite product also eliminates the internal edge block. -/
theorem internal_block_neg_mul (x : Matrix L J R) :
    internalBlock (-x) * internalBlock x = 1 := by
  simpa only [neg_neg] using internal_block_mul_neg (-x)

/-- Eliminating the internal vertices changes only the source-to-penultimate entry.
Its contribution is minus the sum of all left-to-right edges. -/
theorem internal_elimination (x : Matrix L J R) :
    (sourceEdges * internalBlock (-x)) * terminalEdges =
      (!![0, -inputWeight x, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) R) := by
  have hleft (i : Fin 3) (j : J) :
      ((sourceEdges : Matrix (Fin 3) (L ⊕ J) R) * internalBlock (-x)) i (Sum.inr j) =
        if i = 0 then -(∑ l, x l j) else 0 := by
    classical
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    split_ifs with hi
    · simp [sourceEdges, internalBlock, hi]
    · simp [sourceEdges, internalBlock, hi]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;> simp [terminalEdges, hleft, inputWeight]
  rw [Finset.sum_comm]

/-- The determinant of the two-layer closed graph equals the input sum minus the threshold. -/
theorem determinant_instance_eq (x : Matrix L J R) (threshold : R) :
    (determinantInstance x threshold).det = inputWeight x - threshold := by
  let inverse : Invertible (internalBlock x) :=
    ⟨internalBlock (-x), internal_block_neg_mul x, internal_block_mul_neg x⟩
  rw [determinantInstance, Matrix.det_fromBlocks₂₂]
  change (internalBlock x).det *
      (endpointBlock threshold - sourceEdges * internalBlock (-x) * terminalEdges).det = _
  have hdet : (internalBlock x).det = 1 := by
    simp [internalBlock]
  rw [hdet, one_mul, internal_elimination, Matrix.det_fin_three]
  simp [endpointBlock, Matrix.sub_apply]
  ring

/-- The zero-determinant decision problem exactly recovers equality to the input sum. -/
theorem determinant_instance_singular_iff (x : Matrix L J R) (threshold : R) :
    (determinantInstance x threshold).det = 0 ↔ inputWeight x = threshold := by
  rw [determinant_instance_eq, sub_eq_zero]

omit [Fintype L] [Fintype J] in
/-- The left-to-right entries of the determinant instance each read one input entry. -/
theorem determinant_instance_input_entry (x : Matrix L J R) (threshold : R) (i : L) (j : J) :
    determinantInstance x threshold (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = x i j := by
  simp [determinantInstance, internalBlock]

/-- With n vertices on each side, only 2n+3 vertices are needed for the reduction. -/
theorem determinant_instance_card (n : ℕ) :
    Fintype.card (Fin 3 ⊕ (Fin n ⊕ Fin n)) = 2 * n + 3 := by
  simp
  omega

end Qatlib.Papers.DetQuery09
