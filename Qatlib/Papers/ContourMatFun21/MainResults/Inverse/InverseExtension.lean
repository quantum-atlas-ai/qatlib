/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ContourMatFun21.MainResults.Common.BlockEncodingDefs
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


set_option backward.isDefEq.respectTransparency false

/-!
# ContourMatFun21 — §2.4–2.5 inverse and extension

Fixed arXiv:2106.08076v2 (Takahira–Ohashi–Sogabe–Usuda).

* Proposition 9 (p. 10, Eq. (13)-(14)) — block-encoding of the inverse of a
  Hermitian matrix via QSVT.
* Proposition 10 (p. 11, Eq. (18)) — block-encoding of the extension
  `Ā = A ⊗ |0⟩⟨1| + A† ⊗ |1⟩⟨0|`.
* Proposition 11 (p. 11, Eq. (19)) — recovering `A⁻¹` from a block encoding of
  `Ā⁻¹`.

The extension circuit of Proposition 10 is written out explicitly
(`extendedCircuit`); its `(α, a, 2ε)` conclusion is a genuine operator-norm
statement.  Proposition 9 is QSVT-based (odd polynomial approximation of `1/x`,
GSLW Theorem 56 / Corollary 69) and is recorded as an existence statement with
the source parameters.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

namespace Qatlib.Papers.ContourMatFun21.MainResults
open Qatlib.Papers.ContourMatFun21.MainResults

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-! ## Small 2×2 building blocks -/

/-- `|0⟩⟨0|` on a single qubit. -/
def proj0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun b b' => if b = 0 ∧ b' = 0 then 1 else 0

/-- `|1⟩⟨1|` on a single qubit. -/
def proj1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun b b' => if b = 1 ∧ b' = 1 then 1 else 0

/-- `|0⟩⟨1|` on a single qubit. -/
def ket01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun b b' => if b = 0 ∧ b' = 1 then 1 else 0

/-- `|1⟩⟨0|` on a single qubit. -/
def ket10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun b b' => if b = 1 ∧ b' = 0 then 1 else 0

/-- The Pauli `σx` on a single qubit. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun b b' => if b ≠ b' then 1 else 0

/-- The extended matrix `Ā = A ⊗ |0⟩⟨1| + A† ⊗ |1⟩⟨0|` of Eq. (17), an operator
on the system `I × Fin 2` (the extra qubit is the extension qubit). -/
def extendedMatrix (A : Matrix I I ℂ) : Matrix (I × Fin 2) (I × Fin 2) ℂ :=
  TensorGate A ket01 + TensorGate Aᴴ ket10

/-- The extension circuit `(U ⊗ |0⟩⟨0| + U† ⊗ |1⟩⟨1|)(I ⊗ σx)` of Proposition 10,
an operator on the ancilla `J` and system `I × Fin 2`.  This is the matrix with
ancilla `J` written first, i.e. `J × (I × Fin 2)`. -/
def extendedCircuit (U : Matrix (J × I) (J × I) ℂ) :
    Matrix (J × (I × Fin 2)) (J × (I × Fin 2)) ℂ :=
  Matrix.reindex (Equiv.prodAssoc J I (Fin 2)) (Equiv.prodAssoc J I (Fin 2))
    ((TensorGate U proj0 + TensorGate Uᴴ proj1) *
      TensorGate (1 : Matrix (J × I) (J × I) ℂ) sigmaX)

/-! ## Proposition 9 -/
end Qatlib.Papers.ContourMatFun21.MainResults
