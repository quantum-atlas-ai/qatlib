module

import Qatlib.Concepts.LearningAccess.InputModels.ReadoutGeometry
import Mathlib.Tactic.NormNum

/-!
# Learning access consumer

Check a two-coordinate nonuniform SQ law, actual coherently prepared rows and
uncomputation, the complex Gram orientation, and the distinct call and storage charges.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators ENNReal ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Concepts.LearningAccess.InputModels
open Qatlib.Foundations.PureStateMath (ApplyGate PauliX pauliX_unitary permMatrix)

noncomputable section

/-- The SQ witness has two nonzero amplitudes and a nontrivial relative phase. -/
private def signal : EuclideanSpace ℂ (Fin 2) :=
  (WithLp.equiv 2 _).symm ![3, 4 * Complex.I]

/-- The squared Euclidean norm of the original vector is twenty-five. -/
private theorem signal_norm_sq : ‖signal‖ ^ 2 = 25 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [signal, WithLp.equiv_symm_apply, PiLp.toLp_apply, norm_mul]

/-- Positive Euclidean norm supplies the nonzero input required for sampling. -/
private theorem signal_nonzero : signal ≠ 0 := by
  intro h
  have hn := signal_norm_sq
  simp [h] at hn

example : (exactSampleQuery signal signal_nonzero).sample 2 (![0, 1]) =
    ENNReal.ofReal (144 / 625) := by
  rw [(exactSampleQuery signal signal_nonzero).sample_eq, Fin.prod_univ_two]
  unfold lengthSquareMass
  rw [signal_norm_sq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num [signal, WithLp.equiv_symm_apply, PiLp.toLp_apply, norm_mul]

/-- Two unit rows in a two-dimensional register, with the row index choosing the basis ket. -/
private def rows (i : Bool) : EuclideanSpace ℂ Bool := EuclideanSpace.single i 1

/-- Identity and bit flip prepare two distinct rows from the same clean workspace. -/
private def preparation : IndexedPreparation false rows where
  nonzero i := by
    intro h
    have hn : ‖rows i‖ = 1 := by simp [rows]
    simp [h] at hn
  row i :=
    { gate := if i then PauliX else 1
      unitary := by
        cases i
        · exact (Matrix.unitaryGroup Bool ℂ).one_mem
        · exact pauliX_unitary
      column_eq := by
        intro j
        cases i <;> cases j <;>
          simp [amplitudeState, rows, PauliX, permMatrix] }

example :
    ApplyGate preparation.oracle (fun k => if k.2 = false then (3 : ℂ) else 0)
      (true, true) = 3 := by
  simpa [rows, amplitudeState] using
    indexed_oracle_clean preparation (fun _ => (3 : ℂ)) true true

example :
    ApplyGate (controlledOracle preparation.oracle).conjTranspose
      (ApplyGate (controlledOracle preparation.oracle) (fun k => if k.1 then 3 else 1)) =
        (fun k => if k.1 then 3 else 1) :=
  adjoint_uncomputes _ (controlled_oracle_unitary _ (indexed_oracle_unitary preparation)) _

example :
    ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) 1 (rows false) -
      Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) 0 (rows false)‖ ≤ 1 * ‖rows false‖ :=
  oracle_error_uniform 1 0 1 (by simp) (rows false)

example :
    ‖amplitudeState (centroidReferenceVector false (rows true) rows)‖ = 1 :=
  norm_centroid_reference _ _ _ (preparation.nonzero true)

example :
    (pureOutputMatrix (rows false) - pureOutputMatrix (rows true)).traceNorm ≤
      2 * ‖rows false - rows true‖ :=
  pure_output_trace_error _ _ (by simp [rows]) (by simp [rows])

/-- A one-row matrix whose right Gram factor has nonreal off-diagonal entries. -/
private def complexRow : Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ j => ![1, Complex.I] j

example : columnDensity complexRow 0 1 ≠ columnDensity (complexRow.map conj) 0 1 := by
  have he : ‖coefficientVector complexRow‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    norm_num [coefficientVector, WithLp.equiv_symm_apply, PiLp.toLp_apply, complexRow,
      Fin.sum_univ_two]
  have hn : ‖coefficientVector complexRow‖ ≠ 0 := by
    intro h
    norm_num [h] at he
  have hnc : (‖coefficientVector complexRow‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [column_density_eq_transpose_gram, column_density_conjugate_eq_gram]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_one]
  intro h
  have h' := mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hnc)) h
  have him := congrArg Complex.im h'
  norm_num [complexRow, Complex.star_def, Complex.conj_I] at him

/-- Finite resource charges for a padded two-by-four data layout. -/
private def charges : AccessLedger where
  loadTime := (denseMatrixLayout 1 2).1
  treeBuildTime := (denseMatrixLayout 1 2).2
  callTime := fun op => if op = .controlledInverse then 5 else 2
  rawWords := 8
  treeWords := (denseMatrixLayout 1 2).2
  oracleWords := 3
  workspaceWords := 4
  outputWords := 2

example : charges.totalTime [.phi, .prepare, .controlledInverse, .readout] = 36 := by decide
example : charges.totalWords = 34 := by decide

#print axioms sum_length_square_mass
#print axioms hierarchical_length_square_mass
#print axioms indexed_oracle_clean
#print axioms adjoint_uncomputes
#print axioms oracle_error_uniform
#print axioms centroid_distance_from_prepared_columns
#print axioms pure_output_trace_error
#print axioms column_density_normalized
#print axioms column_density_eq_transpose_gram
#print axioms column_density_conjugate_eq_gram
