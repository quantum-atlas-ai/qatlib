/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.NestedComm

/-!
# Exact two-by-two witness for the two double-bracket displays

For the Hermitian Pauli inputs V = Z and H = X, the double commutator is 4Z.
The neighboring display in the fixed preprint inserts the imaginary unit and gives
4iZ instead. Their diagonal entries distinguish the two expressions exactly.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.MatrixAlgebra

namespace Qatlib.Papers.BracketFlow22.MainResults

/-- The diagonal Pauli input playing the role of the fixed (V). -/
def witnessV : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The off-diagonal Pauli input playing the role of the initial (H). -/
def witnessH : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Both of the explicit two-by-two inputs are Hermitian. -/
theorem witness_hermitian : witnessV.IsHermitian ∧ witnessH.IsHermitian := by
  constructor <;> refine Matrix.ext fun i j => ?_
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessV, witnessH, Matrix.conjTranspose_apply, Complex.star_def]

/-- The literal page-2 double commutator equals (4Z) on the witness. -/
theorem witness_double_commutator :
    NestedComm.comm (NestedComm.comm witnessV witnessH) witnessH = (4 : ℂ) • witnessV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [NestedComm.comm, witnessV, witnessH, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]

/-- Carrying the factor (i) through the computed double bracket gives (4iZ). -/
theorem witness_printed_rhs :
    Complex.I • NestedComm.comm (NestedComm.comm witnessV witnessH) witnessH = (4 * Complex.I) • witnessV := by
  rw [witness_double_commutator, smul_smul, mul_comm Complex.I]

/-- The two displays disagree even with both Hermitian input conditions satisfied. -/
theorem witness_display_mismatch :
    Complex.I • NestedComm.comm (NestedComm.comm witnessV witnessH) witnessH ≠
      NestedComm.comm (NestedComm.comm witnessV witnessH) witnessH := by
  rw [witness_printed_rhs, witness_double_commutator]
  intro he
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).im) he
  norm_num [witnessV, Matrix.smul_apply, smul_eq_mul, Complex.mul_im] at h

end Qatlib.Papers.BracketFlow22.MainResults
