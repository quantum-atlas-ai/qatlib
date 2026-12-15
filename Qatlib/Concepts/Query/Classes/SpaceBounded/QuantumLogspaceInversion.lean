/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Data.Nat.Log
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.LinearSystems.NearOptimalPseudoinverseLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chebyshev inversion and compiled workspace

The public reciprocal polynomial yields a uniform Euclidean operator-norm bound
in a supplied unitary spectral basis. Positive eigenvalues use the polynomial
directly. For complex normal spectra, the polynomial acts on squared moduli and
the result is multiplied by the conjugate eigenvalue.

The public projected-unitary compiler also gives a separate inverse block encoding
using its singular-value transform. Its instruction matrices share one ambient
register and two Boolean ancillas. The space bound concerns that register layout,
with the ambient width supplied by the encoding.
-/

@[expose] public section

namespace Qatlib.Concepts.SpaceBounded.QuantumLogspaceInversion

open Matrix Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open scoped Matrix.Norms.L2Operator

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Place the given diagonal entries in the specified orthonormal eigenbasis. -/
noncomputable def spectralMatrix (U : unitary (Matrix ι ι ℂ)) (values : ι → ℂ) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal values)

/-- Products in the same eigenbasis multiply the spectral entries. -/
theorem spectralMatrix_mul (U : unitary (Matrix ι ι ℂ)) (x y : ι → ℂ) :
    spectralMatrix U x * spectralMatrix U y = spectralMatrix U (fun i => x i * y i) := by
  rw [spectralMatrix, spectralMatrix, spectralMatrix, ← map_mul, diagonal_mul_diagonal]

/-- Nonzero eigenvalues give a two-sided inverse by coordinatewise reciprocation. -/
theorem spectralMatrix_inverse (U : unitary (Matrix ι ι ℂ)) (x : ι → ℂ)
    (nonzero : ∀ i, x i ≠ 0) :
    spectralMatrix U x * spectralMatrix U (fun i => (x i)⁻¹) = 1 ∧
      spectralMatrix U (fun i => (x i)⁻¹) * spectralMatrix U x = 1 := by
  have one : spectralMatrix U (1 : ι → ℂ) = 1 := by
    change Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal (fun _ => 1)) = 1
    rw [diagonal_one, map_one]
  rw [spectralMatrix_mul, spectralMatrix_mul]
  constructor
  · rw [show (fun i => x i * (x i)⁻¹) = (1 : ι → ℂ) from
      funext fun i => mul_inv_cancel₀ (nonzero i), one]
  · rw [show (fun i => (x i)⁻¹ * x i) = (1 : ι → ℂ) from
      funext fun i => inv_mul_cancel₀ (nonzero i), one]

/-- A uniform spectral error controls the Euclidean operator norm after unitary conjugation. -/
theorem spectralMatrix_error_le (U : unitary (Matrix ι ι ℂ)) (x y : ι → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (points : ∀ i, ‖x i - y i‖ ≤ ε) :
    ‖spectralMatrix U x - spectralMatrix U y‖ ≤ ε := by
  change ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal x) -
    Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal y)‖ ≤ ε
  rw [← map_sub, diagonal_sub x y, Unitary.conjStarAlgAut_apply]
  change ‖(U : Matrix ι ι ℂ) * diagonal (fun i => x i - y i) *
    (star U : unitary (Matrix ι ι ℂ))‖ ≤ ε
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hε).mpr points

/-- The Chebyshev inverse on a positive spectral interval has operator error at most `2ε`. -/
theorem positive_inverse_error (U : unitary (Matrix ι ι ℂ)) (x : ι → ℝ) (κ ε : ℝ)
    (hκ : 1 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (spectrum : ∀ i, κ⁻¹ ≤ x i ∧ x i ≤ 1) :
    ‖spectralMatrix U (fun i => Complex.ofReal ((nearOptimalReciprocalPolynomial κ ε).eval (x i))) -
      spectralMatrix U (fun i => ((x i)⁻¹ : ℝ))‖ ≤ 2 * ε := by
  apply spectralMatrix_error_le U _ _ (by positivity)
  intro i
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have nonneg : 0 ≤ x i := (inv_nonneg.mpr (zero_lt_one.trans hκ).le).trans (spectrum i).1
  exact nearOptimalReciprocal_error_of_abs κ ε hκ hε hε' (x i)
    (by simpa only [Set.mem_Icc, abs_of_nonneg nonneg] using spectrum i)

/-- Approximate the reciprocal of a normal eigenvalue via a polynomial in its squared modulus. -/
noncomputable def normalReciprocal (κ ε : ℝ) (z : ℂ) : ℂ :=
  (star z) * Complex.ofReal ((nearOptimalReciprocalPolynomial (κ ^ 2) ε).eval (‖z‖ ^ 2))

/-- The squared-modulus construction has uniform scalar error on a complex annulus. -/
theorem normalReciprocal_error (κ ε : ℝ) (hκ : 1 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (z : ℂ) (lower : κ⁻¹ ≤ ‖z‖) (upper : ‖z‖ ≤ 1) :
    ‖normalReciprocal κ ε z - z⁻¹‖ ≤ 2 * ε := by
  have sqLower : (κ ^ 2)⁻¹ ≤ ‖z‖ ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_lt_one.trans hκ).le) lower 2
  have sqUpper : ‖z‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) upper 2
  have err := nearOptimalReciprocal_error_of_abs (κ ^ 2) ε (by nlinarith) hε hε'
    (‖z‖ ^ 2) ⟨by simpa only [abs_of_nonneg (sq_nonneg ‖z‖)] using sqLower,
      by simpa only [abs_of_nonneg (sq_nonneg ‖z‖)] using sqUpper⟩
  rw [normalReciprocal, Complex.inv_def, Complex.normSq_eq_norm_sq]
  change ‖(star z) * _ - (star z) * _‖ ≤ _
  rw [← mul_sub, norm_mul, norm_star, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left err (norm_nonneg z)).trans
    (mul_le_of_le_one_left (by positivity) upper)

/-- The scalar complex-annulus bound transfers to the normal matrix in its unitary eigenbasis. -/
theorem normal_inverse_error (U : unitary (Matrix ι ι ℂ)) (x : ι → ℂ) (κ ε : ℝ)
    (hκ : 1 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (spectrum : ∀ i, κ⁻¹ ≤ ‖x i‖ ∧ ‖x i‖ ≤ 1) :
    ‖spectralMatrix U (fun i => normalReciprocal κ ε (x i)) -
      spectralMatrix U (fun i => (x i)⁻¹)‖ ≤ 2 * ε :=
  spectralMatrix_error_le U _ _ (by positivity)
    (fun i => normalReciprocal_error κ ε hκ hε hε' (x i) (spectrum i).1 (spectrum i).2)

end Spectrum

/-- The ambient block encoding's work register and the two Boolean compiler ancillas. -/
def compiledWorkQubits (blockWork : ℕ) : ℕ := blockWork + 2

/-- Every instruction of the public two-branch word has enough basis slots in this width. -/
theorem compiled_card_le (H : Type*) [Fintype H] {data blockWork : ℕ}
    (ambient : Fintype.card H ≤ 2 ^ (data + blockWork)) :
    Fintype.card (Bool × (Bool × H)) ≤ 2 ^ (data + compiledWorkQubits blockWork) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      compiledWorkQubits, ← Nat.add_assoc, pow_add]
  calc
    2 * (2 * Fintype.card H) ≤ 2 * (2 * 2 ^ (data + blockWork)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 ambient)
    _ = _ := by ring

/-- The minimum padded ambient address width plus two qubits serves the same word at any degree. -/
theorem compiled_card_le_padded (H : Type*) [Fintype H] :
    Fintype.card (Bool × (Bool × H)) ≤ 2 ^ (Nat.clog 2 (Fintype.card H) + 2) := by
  simpa only [Nat.add_zero, compiledWorkQubits] using
    compiled_card_le H (data := Nat.clog 2 (Fintype.card H)) (blockWork := 0)
      (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card H))

/-- A compiled reciprocal word satisfies both the inverse block-error bound and the work-qubit
bound on the same register. Its phase count is at most `32 κ log(κ/ε)`. -/
theorem compiled_inverse_workspace
    (H I O : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (A : Matrix O I ℂ) (U : Matrix H H ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) (κ ε : ℝ) (data blockWork : ℕ)
    (hκ : 1 < κ) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (ambient : Fintype.card H ≤ 2 ^ (data + blockWork))
    (encoding : ProjectedUnitaryEncoding A U L R)
    (spectrum : ∀ i : Fin (Fintype.card I), 0 < matrixSingularValues A i →
      κ⁻¹ ≤ matrixSingularValues A i) :
    let J := nearOptimalReciprocalJ κ ε
    let c : ℝ := (4 * (J : ℝ))⁻¹
    ∃ phases : List ℝ, phases.length = 2 * J + 1 ∧
      (phases.length : ℝ) ≤ 32 * κ * Real.log (κ / ε) ∧
      Fintype.card (Bool × (Bool × H)) ≤ 2 ^ (data + compiledWorkQubits blockWork) ∧
      BlockEncoding ((c : ℂ) • matrixPseudoinverse A)
        (sourceRealWord U (rangeProjector R) (rangeProjector L) phases)ᴴ
        (sourceAverageClean R) (sourceAverageClean L) 1 (2 * c * ε) := by
  obtain ⟨phases, length, _, _, error⟩ :=
    nearOptimalReciprocal_inverse_word H I O A U L R κ ε hκ hε hε' encoding spectrum
  refine ⟨phases, length, ?_, compiled_card_le H ambient, error⟩
  rw [length]
  exact (nearOptimalReciprocal_family_degree_parity κ ε hκ hε hε').2.2.2.2.2

end Qatlib.Concepts.SpaceBounded.QuantumLogspaceInversion
