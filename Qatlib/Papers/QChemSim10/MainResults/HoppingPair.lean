/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# Isolated and conjugate-paired Jordan–Wigner hopping

The occupation basis is ordered as `00, 01, 10, 11`. The operators use the suffix
parity convention of [Kassal et al.](https://arxiv.org/abs/1007.2648v1), Section 3.1.
The two-mode example isolates the
unitarity issue in Eq. (6). It applies even on the one-particle sector.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.QChemSim10.MainResults

/-- The first annihilator in the suffix parity convention. -/
def annihilateFirst : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1;
  0, 0, 0, 0; 0, 0, 0, 0]

/-- The second annihilator in the suffix parity convention. -/
def annihilateSecond : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 0, 0;
  0, 0, 0, 1; 0, 0, 0, 0]

/-- Isolated hopping from the second mode to the first. -/
def hopping : Matrix (Fin 4) (Fin 4) ℂ := star annihilateFirst * annihilateSecond

/-- The hopping matrix has just the `(10, 01)` entry. -/
theorem hopping_eq_single :
    hopping = Matrix.single 2 1 (1 : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hopping, annihilateFirst, annihilateSecond, Matrix.single, Matrix.mul_apply,
      Matrix.star_eq_conjTranspose, Fin.sum_univ_four]

/-- The isolated hopping generator is non-Hermitian. -/
theorem hopping_not_hermitian : star hopping ≠ hopping := by
  intro h
  have he := congr_fun₂ h (2 : Fin 4) (1 : Fin 4)
  norm_num [hopping_eq_single, Matrix.star_eq_conjTranspose, Matrix.single] at he

/-- The isolated hopping generator squares to zero. -/
theorem hopping_sq : hopping ^ 2 = 0 := by
  rw [hopping_eq_single, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.single, Matrix.mul_apply]

/-- The isolated exponential terminates at the linear term. -/
theorem exp_smul_hopping (z : ℂ) :
    exp (z • hopping) = 1 + z • hopping := by
  rw [exp_eq_tsum ℚ]
  change (∑' n : ℕ, ((n.factorial : ℚ)⁻¹) • (z • hopping) ^ n) = 1 + z • hopping
  rw [tsum_eq_sum (s := {0, 1})]
  · simp
  · intro n hn
    have hn₂ : 2 ≤ n := by simp at hn; omega
    have hz : (z • hopping) ^ 2 = 0 := by rw [smul_pow, hopping_sq, smul_zero]
    rw [← Nat.sub_add_cancel hn₂, pow_add, hz, mul_zero, smul_zero]

/-- At any nonzero time, the squared norm on the occupied input column is strictly above one. -/
theorem isolated_exp_not_unitary (t : ℝ) (ht : t ≠ 0) :
    exp ((-(t : ℂ) * Complex.I) • hopping) ∉ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [exp_smul_hopping, hopping_eq_single]
  intro h
  have he := congr_fun₂ (Matrix.mem_unitaryGroup_iff'.mp h) (1 : Fin 4) (1 : Fin 4)
  have hr := congrArg Complex.re he
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single,
    Matrix.one_apply] at hr
  nlinarith [sq_pos_of_ne_zero ht]

/-- Hopping combined with its reverse and the conjugated amplitude. -/
def pairedHopping (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  z • hopping + star z • star hopping

/-- Pairing conjugate amplitudes yields a Hermitian generator. -/
theorem paired_hopping_hermitian (z : ℂ) :
    star (pairedHopping z) = pairedHopping z := by
  simp [pairedHopping, add_comm]

/-- Real-time evolution by the conjugate-paired hopping generator is unitary. -/
theorem paired_hopping_exp_unitary (z : ℂ) (t : ℝ) :
    exp ((-(t : ℂ) * Complex.I) • pairedHopping z) ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  let : NormedAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, paired_hopping_hermitian, ← neg_smul]
  congr 1
  simp

end Qatlib.Papers.QChemSim10.MainResults
