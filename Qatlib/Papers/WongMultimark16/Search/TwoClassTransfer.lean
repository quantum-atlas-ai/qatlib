/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.AnalogOverlap
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exact transfer with two marked vertices per clique

[WongMultimark2016], Appendix B.3 and Figure 7a, gives a two-color quotient
with marked fraction p = 2/M. At the jumping rate 1/M the diagonal entries
are −1−p and −(1−p), and the off-diagonal entries are −√(p(1−p)).
The initial state has coordinates (√p, √(1−p)). Factoring the quotient as the
negative sum of the initial and marked projectors yields its exact finite-size
transfer probability. The vertex-space quotient construction is assumed here.
-/

@[expose] public section

namespace Qatlib.Papers.WongMultimark16

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AnalogDigital96.MainResults.AnalogSearch
open scoped Matrix

/-- The uniform vertex state in normalized marked and unmarked color coordinates. -/
noncomputable def twoClassStart (p : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt p : ℂ), (Real.sqrt (1 - p) : ℂ)]

/-- The resonant two-color Hamiltonian of Figure 7a in marked-fraction coordinates. -/
noncomputable def twoClassHamiltonian (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(1 + p : ℝ), (-Real.sqrt (p * (1-p)) : ℝ);
     (-Real.sqrt (p * (1-p)) : ℝ), (-(1-p) : ℝ)]

/-- Substitution of the source rate into the displayed Appendix B.3 matrix gives
the marked-fraction Hamiltonian for a clique of size greater than two. -/
theorem two_class_source_matrix (size : ℝ) (hs : 2 < size) :
    let edge := Real.sqrt (2 * (size - 2))
    (-(size : ℂ)⁻¹) • !![2 + (size : ℂ), (edge : ℂ); (edge : ℂ), (size : ℂ) - 2] =
      twoClassHamiltonian (2 / size) := by
  have hpos : 0 < size := by linarith
  have hc : (size : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hq : 0 ≤ 1 - 2 / size := sub_nonneg.mpr ((div_le_one hpos).mpr hs.le)
  have he : Real.sqrt (2 / size * (1 - 2 / size)) = Real.sqrt (2 * (size-2)) / size := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg (by positivity) hq), div_pow,
      Real.sq_sqrt (by nlinarith : 0 ≤ 2 * (size-2))]
    field_simp
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoClassHamiltonian, Matrix.smul_apply, he] <;>
    field_simp [hc] <;> ring

/-- The two-class quotient is the analog search Hamiltonian with energy minus one. -/
theorem two_class_projectors (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    twoClassHamiltonian p = analogHamiltonian (-1) (twoClassStart p) (Ket 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoClassHamiltonian, analogHamiltonian, outerProduct_apply, twoClassStart, Ket,
      Matrix.smul_apply, Real.sqrt_mul hp, ← Complex.ofReal_mul, Real.mul_self_sqrt hp,
      Real.mul_self_sqrt (sub_nonneg.mpr hq)]
  ring

/-- The marked probability for the exact uniform initial state at arbitrary time.
For Figure 7a the marked fraction is two divided by the clique size. -/
theorem two_class_probability (p time : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ‖(HamiltonianEvolution (twoClassHamiltonian p) time *ᵥ twoClassStart p) 0‖ ^ 2 =
      Real.sin (Real.sqrt p * time) ^ 2 + p * Real.cos (Real.sqrt p * time) ^ 2 := by
  have hs : Normalized (twoClassStart p) := by
    simp [Normalized, twoClassStart, Fin.sum_univ_two, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hq)]
  have hx : Inner (twoClassStart p) (Ket 0) = (Real.sqrt p : ℂ) := by
    simp [inner_apply, twoClassStart, Ket]
  have h := analog_search_probability (-1) (Real.sqrt p) time (twoClassStart p) (Ket 0)
    hs (normalized_ket 0) hx
  rw [← two_class_projectors p hp hq] at h
  simpa only [inner_apply, Fin.sum_univ_two, Ket, ↓reduceIte, one_ne_zero,
    map_one, map_zero, one_mul, zero_mul, add_zero, neg_one_mul, neg_mul,
    Real.sin_neg, neg_sq, Real.cos_neg, Real.sq_sqrt hp] using h

/-- The finite two-color quotient attains unit marked probability at the Table 2
time for every clique size larger than two. -/
theorem two_class_transfer_time (size : ℝ) (hs : 2 < size) :
    let p := 2 / size
    ‖(HamiltonianEvolution (twoClassHamiltonian p) (Real.pi / 2 * Real.sqrt (size / 2))
      *ᵥ twoClassStart p) 0‖ ^ 2 = 1 := by
  have hsize : 0 < size := by linarith
  have hp : 0 < 2 / size := by positivity
  have hq : 2 / size ≤ 1 := (div_le_one hsize).mpr hs.le
  dsimp only
  rw [two_class_probability _ _ hp.le hq]
  have hprod : Real.sqrt (2 / size) * Real.sqrt (size / 2) = 1 := by
    rw [← Real.sqrt_mul hp.le]
    field_simp
    simp
  rw [show Real.sqrt (2 / size) * (Real.pi / 2 * Real.sqrt (size / 2)) = Real.pi / 2 by
    calc
      _ = Real.pi / 2 * (Real.sqrt (2 / size) * Real.sqrt (size / 2)) := by ring
      _ = _ := by rw [hprod, mul_one]]
  norm_num

end Qatlib.Papers.WongMultimark16
