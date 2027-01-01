/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PolarDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Solving the local least-squares equation with a singular marginal

For a Hermitian change `Y` of an input with density `ρ` the tangent
`−iA` satisfies the stationarity equations of arXiv:1901.07653v3,
Eqs. (8)–(14), when `Aρ + ρA = i(Yρ − ρY)`. In a spectral basis for
`ρ` the coefficient between eigenspaces `p` and `q` is `i(q-p)/(p+q)`.
The zero block is set to zero. The norm bound follows from the absolute
values of the coefficients, with no inverse minimum eigenvalue.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-- Matrix form of the local normal equation in a basis in which the
density has eigenvalues `p`. The joint zero block has value zero. -/
def response (p : D → ℝ) (Y : Matrix D D ℂ) : Matrix D D ℂ :=
  Matrix.of fun i j => (Complex.I * (((p j - p i) / (p i + p j) : ℝ) : ℂ)) * Y i j

omit [Fintype D] [DecidableEq D] in
private theorem hermitian_response {Y : Matrix D D ℂ} (hy : Y.IsHermitian) (p : D → ℝ) :
    (response p Y).IsHermitian := by
  ext i j
  have h : star (Y j i) = Y i j := congrArg (fun X => X i j) hy.eq
  have he : (p i - p j)/(p j + p i) = -((p j - p i)/(p i + p j)) := by
    rw [add_comm (p j), ← neg_div, neg_sub]
  simp only [Matrix.conjTranspose_apply, response, Matrix.of_apply, he, star_mul, h]
  simp
  ring

private theorem solve_entry {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (((q - p)/(p + q) : ℝ) : ℂ) * ((p : ℂ) + q) = (q : ℂ) - p := by
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    simp [hp', hq']
  · rw [← Complex.ofReal_add, ← Complex.ofReal_mul, div_mul_cancel₀ _ h.ne',
      Complex.ofReal_sub]

private theorem response_eq {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (Y : Matrix D D ℂ) :
    let d := diagonal (fun i => (p i : ℂ))
    response p Y * d + d * response p Y = Complex.I • (Y * d - d * Y) := by
  intro d
  ext i j
  simp only [d, response, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, smul_eq_mul]
  linear_combination (Complex.I * Y i j) * solve_entry (hp i) (hp j)

omit [DecidableEq D] in
private theorem response_size {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (Y : Matrix D D ℂ) :
    spectralFrobenius (response p Y)^2 ≤ spectralFrobenius Y^2 := by
  simp only [spectralFrobenius_sq, Complex.normSq_eq_norm_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  have h : |(p j - p i) / (p i + p j)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (add_nonneg (hp i) (hp j))]
    rcases (add_nonneg (hp i) (hp j)).eq_or_lt with hz | hpos
    · rw [← hz, div_zero]
      exact zero_le_one
    · rw [div_le_iff₀ hpos, one_mul, abs_le]
      constructor <;> linarith [hp i, hp j]
  simp only [response, Matrix.of_apply, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) h

/-- The local Hermitian response to a Hermitian change, evaluated only
from the density and change matrices. Off the physical input domain
the rule returns zero. -/
def solve (ρ Y : Matrix D D ℂ) : Matrix D D ℂ := by
  classical
  exact if h : ρ.PosSemidef then
    let V := h.1.eigenvectorUnitary.val
    V * response h.1.eigenvalues (Vᴴ * Y * V) * Vᴴ
  else 0

/-- An explicit uniformly bounded solution of the local Sylvester
equation in the spectral Frobenius norm for arbitrary positive semidefinite `ρ`, including pure
or unnormalized states. -/
theorem solve_spec {ρ Y : Matrix D D ℂ} (hρ : ρ.PosSemidef) (hy : Y.IsHermitian) :
    (solve ρ Y).IsHermitian ∧
    solve ρ Y * ρ + ρ * solve ρ Y = Complex.I • (Y * ρ - ρ * Y) ∧
    spectralFrobenius (solve ρ Y) ≤ Real.sqrt (Fintype.card D) * ‖Y‖ := by
  let V := hρ.1.eigenvectorUnitary.val
  let p := hρ.1.eigenvalues
  let d := diagonal (fun i => (p i : ℂ))
  let X := Vᴴ * Y * V
  let Z := response p X
  have hv : Vᴴ * V = 1 := hρ.1.eigenvectorUnitary.property.1
  have hv' : V * Vᴴ = 1 := hρ.1.eigenvectorUnitary.property.2
  have hx : X.IsHermitian := by
    unfold Matrix.IsHermitian X
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hy.eq,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hz : Z.IsHermitian := hermitian_response hx p
  have hs : solve ρ Y = V * Z * Vᴴ := by rw [solve, dite_eq_left hρ]
  rw [hs]
  refine ⟨?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hz.eq,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · let f := fun A : Matrix D D ℂ => V * A * Vᴴ
    have hm (A B : Matrix D D ℂ) : f (A*B) = f A * f B := by
      dsimp only [f]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]
    have he : ρ = f d := by
      simpa only [Unitary.conjStarAlgAut_apply] using! hρ.1.spectral_theorem
    have hX : Y = f X := by
      dsimp only [f, X]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv', Matrix.one_mul, Matrix.mul_assoc,
        hv', Matrix.mul_one]
    have h : Z * d + d * Z = Complex.I • (X * d - d * X) :=
      response_eq hρ.eigenvalues_nonneg X
    have h' := congrArg f h
    rw [he, hX, show V * Z * Vᴴ = f Z from rfl, ← hm, ← hm, ← hm, ← hm]
    simpa only [f, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul] using h'
  · apply (sq_le_sq₀ (spectralFrobenius_nonneg _) (by positivity)).mp
    rw [spectralFrobenius_right _ _ (by rw [Matrix.conjTranspose_conjTranspose, hv]),
      spectralFrobenius_left _ _ hv, mul_pow, Real.sq_sqrt (by positivity)]
    refine (response_size hρ.eigenvalues_nonneg X).trans ?_
    dsimp only [X]
    rw [spectralFrobenius_right _ _ hv', spectralFrobenius_left _ _
      (by rw [Matrix.conjTranspose_conjTranspose, hv'])]
    exact column_estimate Y

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
