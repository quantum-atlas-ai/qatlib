/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchPlane
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectrum of the full search Hamiltonian

The rank-two perturbation in Eqs. (8)–(11) of [RolandCerf2002] gives
a factorization of the full characteristic polynomial. The unit-energy
multiplicity is `N-2` at interior points and `N-1` at each endpoint,
where the upper branch also has energy one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Polynomial

private def columns (m : Fin N) : Matrix (Fin N) (Fin 2) ℂ :=
  Matrix.of fun i j => if j = 0 then Uniform (Fin N) i else Ket m i

private def rows (m : Fin N) (s : ℝ) : Matrix (Fin 2) (Fin N) ℂ :=
  Matrix.of fun j i => if j = 0 then -(1-(s:ℂ)) * Uniform (Fin N) i else -(s:ℂ) * Ket m i

private theorem factor (m : Fin N) (s : ℝ) :
    hamiltonian m s = columns m * rows m s - Matrix.scalar (Fin N) (-1:ℂ) := by
  rw [map_neg, map_one]
  ext i j
  simp [hamiltonian, columns, rows, Matrix.mul_apply, Fin.sum_univ_two, outerProduct, Uniform,
    Ket, apply_ite (starRingEnd ℂ)]
  split_ifs <;> ring

private theorem compact_factor (hN : 1 < N) (m : Fin N) (s : ℝ) :
    rows m s * columns m =
      !![-(1-(s:ℂ)), -(1-(s:ℂ)) * (Real.sqrt N:ℂ)⁻¹;
        -(s:ℂ) * (Real.sqrt N:ℂ)⁻¹, -(s:ℂ)] := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hN
  have hs : (Real.sqrt (N:ℝ):ℂ)^2 = (N:ℂ) :=
    by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have hp : (Real.sqrt (N:ℝ):ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hN)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rows, columns, Matrix.mul_apply, Uniform, Ket, mul_ite, ite_mul]
  · field_simp
    rw [hs, mul_comm]

private theorem compact_coefficients (hN : 1 < N) (m : Fin N) (s : ℝ) :
    (rows m s * columns m).trace = -1 ∧
    (rows m s * columns m).det = ((reducedHam N s).det:ℂ) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hN
  have hs : (Real.sqrt (N:ℝ):ℂ)^2 = (N:ℂ) :=
    by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have hp : (Real.sqrt (N:ℝ):ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hN)).ne'
  rw [compact_factor hN, reducedHam_det (by exact_mod_cast hN.le : (1:ℝ) ≤ N)]
  constructor
  · simp [Matrix.trace, Fin.sum_univ_two]
    ring
  · simp [Matrix.det_fin_two]
    field_simp
    rw [hs]
    ring

/-- Complete characteristic polynomial in dimension `N`, with the two
gap branches separated from the unit-energy complement. -/
theorem spectrum (hN : 1 < N) (m : Fin N) (s : ℝ) :
    (hamiltonian m s).charpoly =
      (X - C (1:ℂ)) ^ (N-2) *
        ((X - C (lamMinus N s:ℂ)) * (X - C (lamPlus N s:ℂ))) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  obtain ⟨ht, hd⟩ := compact_coefficients hN m s
  rw [factor, Matrix.charpoly_sub_scalar, Matrix.charpoly_mul_comm_of_le _ _ (by simp; omega),
    Fintype.card_fin, Fintype.card_fin, mul_comp, pow_comp, X_comp, map_neg, ← sub_eq_add_neg,
    Matrix.charpoly_fin_two, ht, hd, ← lam_prod hn]
  congr 1
  have he : C (lamPlus N s:ℂ) + C (lamMinus N s:ℂ) = (1 : ℂ[X]) := by
    rw [← map_add, ← Complex.ofReal_add, lam_sum, Complex.ofReal_one, map_one]
  simp only [add_comp, sub_comp, pow_comp, X_comp, mul_comp, C_comp, map_neg, map_one,
    neg_comp, one_comp,
    Complex.ofReal_mul, map_mul]
  linear_combination X * he

private theorem high_eq_one {R s : ℝ} (hR : 1 < R) :
    lamPlus R s = 1 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro hh
    have hz := lam_prod (s := s) hR.le
    have hl : lamMinus R s = 0 := by linarith [lam_sum R s]
    rw [hl, mul_zero, reducedHam_det hR.le] at hz
    have hp : 0 < (R - 1)/R := div_pos (by linarith) (by linarith)
    have h := (mul_eq_zero.mp hz.symm).resolve_right hp.ne'
    exact (mul_eq_zero.mp h).imp_right fun h' => (sub_eq_zero.mp h').symm
  · rintro (rfl | rfl) <;> norm_num [lamPlus, gapSq]

/-- The multiplicity of energy one, explicitly including the two
endpoints where the upper branch meets the complementary subspace. -/
theorem unit_multiplicity (hN : 1 < N) (m : Fin N) (s : ℝ) :
    (hamiltonian m s).charpoly.rootMultiplicity 1 =
      if s = 0 ∨ s = 1 then N - 1 else N - 2 := by
  have hm : (1:ℂ) ≠ lamMinus N s := by
    have he : lamMinus N s < 1 := by unfold lamMinus; linarith [Real.sqrt_nonneg (gapSq N s)]
    exact_mod_cast he.ne.symm
  have hp : (1:ℂ) = lamPlus N s ↔ s = 0 ∨ s = 1 := by
    rw [eq_comm]
    exact_mod_cast high_eq_one (s := s) (by exact_mod_cast hN : (1:ℝ) < N)
  rw [spectrum hN, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _)
      (X_sub_C_ne_zero _)), rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C, ite_eq_right hm]
  split_ifs <;> first | omega | tauto

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
