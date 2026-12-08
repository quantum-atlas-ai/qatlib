/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commutator signs in a periodic harmonic chain

The positive adjoint product and the bare square have opposite signs for
a commutator of self-adjoint observables. The equal-coupling three-site
ring has uniform and transverse modes with frequencies one and two.
The explicit position coefficient gives a nonzero separation-one example
for the sign distinction in Equations (24) and (26).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.HarmMultiOtoc19.MainResults

open Matrix

variable {A : Type*} [Ring A]

/-- The commutator of two self-adjoint insertions is skew-adjoint. -/
theorem commutator_star_neg [StarRing A] (x y : A) (hx : star x = x) (hy : star y = y) :
    star (x * y - y * x) = -(x * y - y * x) := by
  rw [star_sub, star_mul, star_mul, hx, hy, neg_sub]

/-- The positive adjoint product is the negative bare square in the same algebra. -/
theorem adjoint_commutator_product [StarRing A] (x y : A) (hx : star x = x) (hy : star y = y) :
    star (x * y - y * x) * (x * y - y * x) =
      -((x * y - y * x) * (x * y - y * x)) := by
  rw [commutator_star_neg x y hx hy, neg_mul]

/-- Given the canonical commutators on a common invariant domain, the position row
selects exactly the matching position coefficient. -/
theorem evolved_position_commutator [Algebra ℂ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x p : ι → A) (a b : ι → ℂ) (j : ι) (z : ℂ)
    (hx : ∀ i, x i * p j - p j * x i = if i = j then algebraMap ℂ A z else 0)
    (hp : ∀ i, p i * p j - p j * p i = 0) :
    let y := (∑ i, a i • x i) + ∑ i, b i • p i
    y * p j - p j * y = a j • algebraMap ℂ A z := by
  dsimp only
  have sum_comm (v : ι → A) :
      (∑ i, v i) * p j - p j * ∑ i, v i =
        ∑ i, (v i * p j - p j * v i) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  calc
    _ = ((∑ i, a i • x i) * p j - p j * ∑ i, a i • x i) +
          ((∑ i, b i • p i) * p j - p j * ∑ i, b i • p i) := by
      rw [add_mul, mul_add]
      abel
    _ = a j • algebraMap ℂ A z := by
      rw [sum_comm, sum_comm]
      simp_rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hx, hp]
      simp [smul_ite]

/-- A normalized linear expectation reads the bare square of a central operator. -/
theorem central_square_expectation [Algebra ℂ A] (state : A →ₗ[ℂ] ℂ)
    (normalized : state 1 = 1) (c : A) (z : ℂ) (hc : c = algebraMap ℂ A z) :
    state (c * c) = z * z := by
  rw [hc, ← map_mul, Algebra.algebraMap_eq_smul_one, map_smul, normalized,
    smul_eq_mul, mul_one]

/-- Equal on-site frequency squared and bond coupling give this cyclic stiffness matrix. -/
def stiffness : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, -1, -1; -1, 3, -1; -1, -1, 3]

/-- The orthogonal projection onto the uniform position mode. -/
noncomputable def uniform : Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ => 1 / 3

/-- The projection onto the two-dimensional transverse position space. -/
noncomputable def transverse : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - uniform

/-- The two position projections are orthogonal and idempotent. -/
theorem mode_projections :
    uniform * uniform = uniform ∧ transverse * transverse = transverse ∧
    uniform * transverse = 0 ∧ transverse * uniform = 0 := by
  have hu : uniform * uniform = uniform := by
    ext i j
    norm_num [Matrix.mul_apply, uniform, Fin.sum_univ_three]
  refine ⟨hu, ?_, ?_, ?_⟩
  · simp [transverse, sub_mul, mul_sub, hu]
  · simp [transverse, mul_sub, hu]
  · simp [transverse, sub_mul, hu]

/-- The equal-coupling stiffness gives squared frequencies one and four on the two spaces. -/
theorem stiffness_decomposition : stiffness = uniform + (4 : ℝ) • transverse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [stiffness, uniform, transverse, Matrix.one_apply]

/-- The matrix mapping initial positions to positions at time t in a constant interval. -/
noncomputable def positionCoefficient (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.cos t • uniform + Real.cos (2 * t) • transverse

/-- The position propagator starts from the identity at the beginning of the interval. -/
theorem position_coefficient_zero : positionCoefficient 0 = 1 := by
  simp [positionCoefficient, transverse]

/-- Distinct sites have a shared separation-one position coefficient. -/
theorem position_off_diagonal (t : ℝ) (i j : Fin 3) (h : i ≠ j) :
    positionCoefficient t i j = (Real.cos t - Real.cos (2 * t)) / 3 := by
  simp [positionCoefficient, uniform, transverse, h]
  ring

/-- The separation-one coefficient equals one third at time pi over three. -/
theorem nearest_neighbour_coeff :
    positionCoefficient (Real.pi / 3) 0 1 = 1 / 3 := by
  rw [position_off_diagonal _ _ _ (by decide)]
  have h : 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- The scalar coefficient of the central commutator, under the canonical relations. -/
noncomputable def centralCoeff (hbar b : ℝ) : ℂ :=
  Complex.I * (hbar * b : ℝ)

/-- A central commutator coefficient has negative bare square and positive adjoint square. -/
theorem central_scalar_squares (hbar b : ℝ) :
    centralCoeff hbar b * centralCoeff hbar b = -((hbar * b : ℝ) : ℂ)^2 ∧
    star (centralCoeff hbar b) * centralCoeff hbar b = ((hbar * b : ℝ) : ℂ)^2 := by
  let a : ℂ := (hbar * b : ℝ)
  change (Complex.I * a) * (Complex.I * a) = -a^2 ∧
    star (Complex.I * a) * (Complex.I * a) = a^2
  have hstar : star (Complex.I * a) = -(Complex.I * a) := by
    simp [a, star_mul]
    ring
  constructor
  · calc
      (Complex.I * a) * (Complex.I * a) = (Complex.I * Complex.I) * a^2 := by ring
      _ = -a^2 := by rw [Complex.I_mul_I, neg_one_mul]
  · rw [hstar]
    calc
      -(Complex.I * a) * (Complex.I * a) = -(Complex.I * Complex.I) * a^2 := by ring
      _ = a^2 := by rw [Complex.I_mul_I, neg_neg, one_mul]

/-- The bare square disagrees with the intended positive signal for nonzero hbar. -/
theorem nearest_neighbour_sign (hbar : ℝ) (hh : hbar ≠ 0) :
    let z := centralCoeff hbar (positionCoefficient (Real.pi / 3) 0 1)
    z * z ≠ star z * z := by
  dsimp only
  rw [nearest_neighbour_coeff, (central_scalar_squares _ _).1, (central_scalar_squares _ _).2]
  intro h
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg] at h
  have hr := Complex.ofReal_injective h
  have hn : hbar * (1 / 3 : ℝ) ≠ 0 := mul_ne_zero hh (by norm_num)
  have hp := sq_pos_of_ne_zero hn
  linarith

end Qatlib.Papers.HarmMultiOtoc19.MainResults
