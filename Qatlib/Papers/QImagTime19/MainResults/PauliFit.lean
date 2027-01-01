/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FitDirection
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sign of the QITE fit on a physical one-qubit step

For [QImagTime19], use the full Pauli basis, the plus input and the Pauli Z Hamiltonian.
Every positive step in the normalized imaginary-time evolution gives a
nonzero component of Eq. (12) on Pauli Y. Negating any solution of
the printed Eq. (13) strictly improves the objective of Eq. (8).
For the same input the first-order Eq. (5) admits a positive Y coefficient.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliFit

open Matrix RealFit FitDirection
open Qatlib.Foundations.PureStateMath.QubitPauli
open scoped Matrix.Norms.L2Operator

/-- A two-component state with real amplitudes. -/
def pair (x y : ℝ) : State (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm ![(x : ℂ), (y : ℂ)]

/-- Common input amplitude of the plus state. -/
def c : ℝ := Real.sqrt (1/2)

/-- The normalized input used for both fits. -/
def input : State (Fin 2) := pair c c

/-- The four actual one-site generators are Hermitian. -/
theorem hermitian (i : Fin 4) : (pauliMatrix i).IsHermitian := by
  fin_cases i <;> simp [pauliMatrix, Matrix.IsHermitian]

/-- The input is normalized and the Hamiltonian has operator norm one. -/
theorem instance_spec : ‖input‖ = 1 ∧ pauliZ.IsHermitian ∧ ‖pauliZ‖ = 1 := by
  have hs : ‖input‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [input, c, pair, Fin.sum_univ_two, Real.norm_eq_abs]
  exact ⟨by nlinarith [norm_nonneg input], pauliZ_conjTranspose,
    CStarRing.norm_of_mem_unitary pauliZ_unitary⟩

private def raw (τ : ℝ) := act (NormedSpace.exp ((-τ) • pauliZ)) input

private theorem raw_pair (τ : ℝ) :
    raw τ = pair (Real.exp (-τ) * c) (Real.exp τ * c) := by
  have hz : pauliZ = Matrix.diagonal ![(1:ℂ),-1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  rw [raw, hz, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  apply (EuclideanSpace.equiv _ ℂ).injective
  funext i
  simp only [act, input, pair, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_diagonal,
    Pi.smul_apply, Complex.real_smul]
  fin_cases i <;> simp [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]

private theorem raw_pos (τ : ℝ) : 0 < ‖raw τ‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he := congrArg (fun x => amp x 0) h
  rw [raw_pair] at he
  have hc : c ≠ 0 := by unfold c; positivity
  simp [amp, pair, hc] at he

private theorem step_pair (τ : ℝ) :
    displacement input pauliZ τ =
      pair (τ⁻¹ * ((‖raw τ‖)⁻¹ * (Real.exp (-τ) * c) - c))
        (τ⁻¹ * ((‖raw τ‖)⁻¹ * (Real.exp τ * c) - c)) := by
  change (τ : ℂ)⁻¹ • (normalize (raw τ) - input) = _
  rw [raw_pair]
  apply (EuclideanSpace.equiv _ ℂ).injective
  funext i
  fin_cases i <;> simp [pair, normalize, input]

/-- The Y component is positive on every genuine forward filter step. -/
theorem y_positive {τ : ℝ} (hτ : 0 < τ) :
    0 < rhs pauliMatrix input (displacement input pauliZ τ) 2 := by
  have hy (x y : ℝ) :
      rhs pauliMatrix input (pair x y) 2 = 2 * c * (y - x) := by
    simp [rhs, input, pair, pauliMatrix, pauliY, act, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    ring
  rw [step_pair, hy]
  have hc : 0 < c := by unfold c; positivity
  have ht := Real.exp_lt_exp.mpr (show -τ < τ by linarith)
  apply mul_pos (by positivity)
  exact sub_pos.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ht hc)
      (inv_pos.mpr (raw_pos τ))) _) (inv_pos.mpr hτ))

/-- The full Pauli system has a solution of Eq. (13), yet every such
solution gives a strictly larger squared residual than its negative. -/
theorem equation13_counterexample {τ : ℝ} (hτ : 0 < τ) :
    let Δ := displacement input pauliZ τ
    (∃ a, system pauliMatrix input *ᵥ a = -rhs pauliMatrix input Δ) ∧
    ∀ a, system pauliMatrix input *ᵥ a = -rhs pauliMatrix input Δ →
      loss pauliMatrix input Δ (-a) < loss pauliMatrix input Δ a := by
  intro Δ
  constructor
  · simpa only [rhs_neg] using solvable pauliMatrix input (-Δ)
  · intro a ha
    refine strict_improvement _ _ _ ha ?_
    intro he
    exact (y_positive hτ).ne' (congrFun he 2)

private theorem y_image : act pauliY input = (-Complex.I) • act pauliZ input := by
  apply (EuclideanSpace.equiv _ ℂ).injective
  funext i
  fin_cases i <;>
    simp [act, input, pair, pauliY, pauliZ, dotProduct, Fin.sum_univ_two]

/-- The main-text equation (5)
itself is satisfied by a positive Pauli Y coefficient on this input. -/
theorem main_equation {w : ℝ} (hw : 0 < w) :
    let a : Fin 4 → ℝ := fun j => if j = 2 then (Real.sqrt w)⁻¹ else 0
    0 < a 2 ∧ RealFit.gram pauliMatrix input *ᵥ (fun j => (a j : ℂ)) =
      mainRhs pauliMatrix input pauliZ w := by
  intro a
  refine ⟨by simp [a,hw],?_⟩
  funext i
  rw [mainRhs, act_mul, ← FilterIdentity.move]
  simp only [Matrix.mulVec, dotProduct, a, apply_ite Complex.ofReal,
    Complex.ofReal_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [RealFit.gram, Matrix.of_apply, show pauliMatrix 2 = pauliY from rfl,
    y_image, inner_smul_right, div_eq_mul_inv, Complex.ofReal_inv]
  ring

end Qatlib.Papers.QImagTime19.MainResults.PauliFit
