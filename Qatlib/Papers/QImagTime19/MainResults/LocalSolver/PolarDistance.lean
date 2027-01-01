/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PolarGate
public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A near-identity bound for the QITE polar factor

The small-step assertion following Eq. (35) of arXiv:1901.07653v3
requires control in operator norm on the entire domain. For positive
definite inputs the Sylvester equation for the displacement has
entrywise convex weights in two spectral bases. This gives a uniform
estimate with no inverse eigenvalue, which will also allow a limit
argument for singular inputs.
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
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.SuzukiFourth

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem convex_square {a b : ℝ} {x y z : ℂ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : (a:ℂ) * z + z * (b:ℂ) = a * x + y * b) :
    Complex.normSq z ≤ Complex.normSq x + Complex.normSq y := by
  have he : ((a+b:ℝ):ℂ) * z = a * x + y * b := by
    rw [Complex.ofReal_add, add_mul, mul_comm (b:ℂ), h]
  have hm : ‖z‖ ≤ max ‖x‖ ‖y‖ := by
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hb)
    calc
      _ = ‖((a+b:ℝ):ℂ) * z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ a + b)]
      _ ≤ _ := by
        rw [he, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) ha
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le
  simp only [Complex.normSq_eq_norm_sq]
  rcases le_max_iff.mp hm with h | h
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h |>.trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h |>.trans
      (le_add_of_nonneg_left (sq_nonneg _))

/-- The sum of squared column lengths is at most the domain dimension
times the squared operator norm. Used for both the polar gate and the
local least-squares generator. -/
theorem column_estimate (X : Matrix D D ℂ) :
    spectralFrobenius X ^ 2 ≤ Fintype.card D * ‖X‖ ^ 2 := by
  rw [spectralFrobenius_sq, Finset.sum_comm]
  conv_rhs => rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  let x := (EuclideanSpace.equiv D ℂ).symm (Pi.single j 1)
  have hx : ‖x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, apply_ite]
  have hv := Matrix.l2_opNorm_mulVec X x
  rw [hx, mul_one] at hv
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv
  rw [EuclideanSpace.norm_sq_eq] at hs
  simpa [x, Matrix.col, Complex.sq_norm] using hs

private theorem spectral_factors {P : Matrix D D ℂ} (hp : P.IsHermitian) :
    P = hp.eigenvectorUnitary.val * diagonal (fun i => (hp.eigenvalues i : ℂ)) *
      hp.eigenvectorUnitary.valᴴ := by
  simpa only [Unitary.conjStarAlgAut_apply] using! hp.spectral_theorem

private theorem diagonalized {P Q Z A B : Matrix D D ℂ}
    (hp : P.PosSemidef) (hq : Q.PosDef) (he : P * Z + Z * Q = P * A + B * Q) :
    spectralFrobenius Z ^ 2 ≤ spectralFrobenius A ^ 2 + spectralFrobenius B ^ 2 := by
  let V := hp.1.eigenvectorUnitary.val
  let W := hq.1.eigenvectorUnitary.val
  let p := diagonal (fun i => (hp.1.eigenvalues i : ℂ))
  let q := diagonal (fun i => (hq.1.eigenvalues i : ℂ))
  have hv : Vᴴ * V = 1 := hp.1.eigenvectorUnitary.property.1
  have hv' : V * Vᴴ = 1 := hp.1.eigenvectorUnitary.property.2
  have hw : Wᴴ * W = 1 := hq.1.eigenvectorUnitary.property.1
  have hw' : W * Wᴴ = 1 := hq.1.eigenvectorUnitary.property.2
  have hV : Vᴴ * P = p * Vᴴ := by
    calc Vᴴ * P = Vᴴ * (V * p * Vᴴ) := congrArg (Vᴴ * ·) (spectral_factors hp.1)
         _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  have hW : Q * W = W * q := by
    calc Q * W = W * q * Wᴴ * W := congrArg (· * W) (spectral_factors hq.1)
         _ = _ := by rw [Matrix.mul_assoc, hw, Matrix.mul_one]
  let f := fun X : Matrix D D ℂ => Vᴴ * X * W
  have h₁ (X : Matrix D D ℂ) : f (P * X) = p * f X := by
    dsimp [f]
    rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have h₂ (X : Matrix D D ℂ) : f (X * Q) = f X * q := by
    simp only [f, Matrix.mul_assoc, hW]
  have hf (X : Matrix D D ℂ) : spectralFrobenius (f X) = spectralFrobenius X := by
    rw [show f X = _ from rfl, spectralFrobenius_right _ W hw',
      spectralFrobenius_left Vᴴ X (by rw [Matrix.conjTranspose_conjTranspose, hv'])]
  have h : p * f Z + f Z * q = p * f A + f B * q := by
    rw [← h₁, ← h₂, ← h₁, ← h₂]
    simp only [f, ← Matrix.add_mul, ← Matrix.mul_add, he]
  rw [← hf Z, ← hf A, ← hf B]
  simp only [spectralFrobenius_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply convex_square (hp.eigenvalues_nonneg i) (hq.eigenvalues_pos j)
  simpa only [p, q, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] using
    congrArg (fun X => X i j) h

private theorem svd_positive (V W : Matrix.unitaryGroup D ℂ) {X : Matrix D D ℂ}
    {d : D → ℝ} (hd : ∀ i, 0 ≤ d i)
    (h : X = V.val * diagonal (fun i => (d i:ℂ)) * W.valᴴ) :
    ((W * star V).val * X).PosSemidef := by
  let A := diagonal (fun i => (d i : ℂ))
  have hp : A.PosSemidef := Matrix.PosSemidef.diagonal fun i => by
    simp [Complex.nonneg_iff, hd i]
  have hv : V.valᴴ * V.val = 1 := V.property.1
  rw [h]
  change (W.val * V.valᴴ * (V.val * A * W.valᴴ)).PosSemidef
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.valᴴ, ← Matrix.mul_assoc V.valᴴ, hv,
    Matrix.one_mul, ← Matrix.mul_assoc]
  exact hp.mul_mul_conjTranspose_same _

/-- Explicit displacement of the local exponential filter from the
identity. This estimate controls its scaled first-order target even
when the domain density is singular. -/
theorem filter_distance {H : Matrix D D ℂ} (hH : ‖H‖ ≤ 1) (τ : ℝ) :
    ‖1 - filterOp H τ‖ ≤ Real.exp |τ| * |τ| := by
  have hm := mul_le_of_le_one_right (abs_nonneg τ) hH
  rw [norm_sub_rev]
  refine le_trans ?_ (mul_le_mul (Real.exp_le_exp.mpr hm) hm (by positivity)
    (Real.exp_pos _).le)
  simpa [filterOp, suzukiExponentialWord, suzukiMass] using!
    general_trotter_taylor_tail [H] (-τ) 1

private theorem displacement {U ρ H : Matrix D D ℂ} {τ : ℝ}
    (hu : Uᴴ * U = 1) (hρ : ρ.PosDef) (huρ : (U * cross H τ ρ).PosSemidef) :
    spectralFrobenius (1 - U) ^ 2 ≤
      spectralFrobenius (1 - (filterOp H (-τ))ᴴ) ^ 2 +
      spectralFrobenius (1 - filterOp H τ) ^ 2 := by
  let P := U * cross H τ ρ
  have hu₁ : P * U = filterOp H τ * ρ := by
    calc P * U = Pᴴ * U := congrArg (· * U) huρ.1.eq.symm
         _ = _ := by
           rw [show P = _ from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc, hu,
             Matrix.mul_one, cross, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
             hρ.1.eq]
  have hu₂ : P * (filterOp H (-τ))ᴴ = U * ρ := by
    rw [show P = _ from rfl, Matrix.mul_assoc, cross, Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
      invert, Matrix.conjTranspose_one, Matrix.mul_one]
  refine diagonalized huρ hρ ?_
  simp only [show U * cross H τ ρ = P from rfl, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hu₁, hu₂]
  abel

/-- The inverse polar orientation sends the cross matrix to a
positive matrix. This pins down the chosen gate on the input support
even when some singular values vanish. -/
theorem gate_positive (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) :
    ((gate H τ ρ).val * cross H τ ρ).PosSemidef := by
  let h := Matrix.exists_svd_sqrt_eigenvalues (cross H τ ρ)
  exact svd_positive h.choose h.choose_spec.choose (fun _ => Real.sqrt_nonneg _)
    h.choose_spec.choose_spec

/-- On positive definite inputs, the SVD gate is close to the identity
without an inverse spectral gap. The bound uses the Hilbert-space
dimension of the chosen local register. -/
theorem gate_near {H ρ : Matrix D D ℂ} (hH : ‖H‖ ≤ 1) (τ : ℝ) (hρ : ρ.PosDef) :
    ‖(gate H τ ρ).val - 1‖ ≤
      Real.sqrt (2 * Fintype.card D) * (Real.exp |τ| * |τ|) := by
  have hp := gate_positive H τ ρ
  have hu : (gate H τ ρ).valᴴ * (gate H τ ρ).val = 1 := (gate H τ ρ).property.1
  have he := displacement hu hρ hp
  have h₁ : ‖1 - (filterOp H (-τ))ᴴ‖ ≤ Real.exp |τ| * |τ| := by
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    simpa only [abs_neg] using filter_distance hH (-τ)
  have aux (X : Matrix D D ℂ) (hx : ‖X‖ ≤ Real.exp |τ| * |τ|) :
      spectralFrobenius X ^ 2 ≤ Fintype.card D * (Real.exp |τ| * |τ|) ^ 2 :=
    (column_estimate X).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hx) (by positivity))
  rw [norm_sub_rev]
  refine (spectral_operator_norm_le_frobenius _).trans ?_
  apply (sq_le_sq₀ (spectralFrobenius_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact he.trans ((add_le_add (aux _ h₁) (aux _ (filter_distance hH τ))).trans_eq (by ring))

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
