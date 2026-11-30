/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Module.Normalize
public import Qatlib.Papers.QGradient20.Polynomial.Coefficients
public import Qatlib.Papers.QGradient20.DressedUpdate.GradientStep

@[expose] public section

/-!
# Coefficient matrices for multivariate polynomial input

[GaoEtAl2021], Eq. (2), represents a real polynomial as a quadratic form in
homogeneous tensor coordinates. For each monomial in the input support,
we list its variables with multiplicity, append constant coordinates, and
split the resulting length-`2p` word into two tensor indices. We prove that
the generated matrix evaluates the original polynomial and gives its
coordinate derivative in the exact dressed update.

## References

* [Gao et al., 2021][GaoEtAl2021]
-/

namespace Qatlib.Papers.QGradient20

open Qatlib.Papers.QGradient20.Polynomial
open Qatlib.Papers.QGradient20.DressedUpdate
open Qatlib.Papers.QGradient20.FilterBranch

/-- The variables of a monomial, each repeated according to its exponent, followed
by enough constant coordinates to fill both tensor factors. -/
noncomputable def polynomialFactorWord {I : Type} (p : ℕ) (e : I →₀ ℕ) : List (Option I) :=
  e.toMultiset.toList.map some ++ List.replicate (p + p - e.toMultiset.card) none

/-- A monomial of degree at most `2p` pads to exactly `p+p` coordinates. -/
theorem polynomial_factor_word_length {I : Type} (p : ℕ) (e : I →₀ ℕ)
    (he : e.toMultiset.card ≤ 2 * p) : (polynomialFactorWord p e).length = p + p := by
  simp only [polynomialFactorWord, List.length_append, List.length_map,
    Multiset.length_toList, List.length_replicate]
  omega

/-- Index the padded factor word of a supported monomial by its tensor slots. -/
noncomputable def polynomialFactorIndex {I : Type} (p : ℕ) (e : I →₀ ℕ)
    (he : e.toMultiset.card ≤ 2 * p) : Fin (p + p) → Option I :=
  fun j => (polynomialFactorWord p e).get (j.cast (polynomial_factor_word_length p e he).symm)

/-- The product of coordinates in the padded word is the original monomial evaluation. -/
private theorem polynomial_factor_word_product {I : Type} (p : ℕ) (e : I →₀ ℕ)
    (x : I → ℝ) : ((polynomialFactorWord p e).map (homogeneousInput x)).prod =
      e.prod (fun i n => x i ^ n) := by
  rw [polynomialFactorWord, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate]
  simp only [homogeneousInput, Option.elim_none, one_pow, mul_one, List.map_map]
  change (e.toMultiset.toList.map x).prod = _
  rw [Multiset.prod_map_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- Splitting the padded word into the two tensor indices preserves the monomial product. -/
private theorem polynomial_factor_tensor_product {I : Type} (p : ℕ) (e : I →₀ ℕ)
    (he : e.toMultiset.card ≤ 2 * p) (x : I → ℝ) :
    amplitude (homogeneousInput x) (fun j : Fin p => polynomialFactorIndex p e he (j.castAdd p)) *
      amplitude (homogeneousInput x) (fun j : Fin p => polynomialFactorIndex p e he (j.natAdd p)) =
      e.prod (fun i n => x i ^ n) := by
  unfold amplitude
  rw [← Fin.prod_univ_add (fun j => homogeneousInput x (polynomialFactorIndex p e he j))]
  unfold polynomialFactorIndex
  rw [Fin.prod_congr' (fun i => homogeneousInput x ((polynomialFactorWord p e).get i))
    (polynomial_factor_word_length p e he).symm, ← Fin.prod_ofFn]
  change (List.ofFn (fun j : Fin (polynomialFactorWord p e).length =>
    homogeneousInput x (polynomialFactorWord p e)[j])).prod = _
  exact (congrArg List.prod
    (List.ofFn_getElem_eq_map (polynomialFactorWord p e) (homogeneousInput x))).trans
      (polynomial_factor_word_product p e x)

/-- Convert a supported monomial into the tensor coefficient format of [GaoEtAl2021],
Eq. (2), using the requested tensor order. -/
noncomputable def polynomialTensorTerm {I : Type} (p : ℕ) (f : MvPolynomial I ℝ)
    (hf : f.totalDegree ≤ 2 * p) (e : f.support) : Term p I :=
  let he : (e.val : I →₀ ℕ).toMultiset.card ≤ 2 * p := by
    rw [Finsupp.card_toMultiset]
    exact (MvPolynomial.le_totalDegree e.property).trans hf
  let word := polynomialFactorIndex p e.val he
  ⟨f.coeff e.val, (fun j => word (j.castAdd p)), (fun j => word (j.natAdd p))⟩

/-- Build the symmetric coefficient matrix from the supported monomials of a
multivariate polynomial of degree at most `2p`. -/
noncomputable def polynomialCoefficientMatrix {I : Type} [DecidableEq I]
    (p : ℕ) (f : MvPolynomial I ℝ) (hf : f.totalDegree ≤ 2 * p) :
    Matrix (TensorIndex p (Option I)) (TensorIndex p (Option I)) ℝ :=
  coefficientMatrix (polynomialTensorTerm p f hf)

/-- The compiled matrix is symmetric by construction. -/
theorem polynomial_coefficient_matrix_symmetric {I : Type} [DecidableEq I]
    (p : ℕ) (f : MvPolynomial I ℝ) (hf : f.totalDegree ≤ 2 * p) :
    (polynomialCoefficientMatrix p f hf).IsSymm :=
  coefficientMatrix_symmetric _

/-- The tensor quadratic form of the compiled matrix evaluates the original
polynomial at every real input. -/
theorem polynomial_coefficient_matrix_evaluates {I : Type} [Fintype I] [DecidableEq I]
    (p : ℕ) (f : MvPolynomial I ℝ) (hf : f.totalDegree ≤ 2 * p) (x : I → ℝ) :
    objective (polynomialCoefficientMatrix p f hf) (homogeneousInput x) =
      MvPolynomial.eval x f := by
  rw [polynomialCoefficientMatrix, coefficientMatrix_represents, MvPolynomial.eval_eq,
    ← Finset.sum_attach (s := f.support)]
  apply Finset.sum_congr rfl
  intro e _
  simp only [polynomialTensorTerm, mul_assoc]
  rw [polynomial_factor_tensor_product]
  rfl

/-- The compiled tensor gradient in a nonconstant coordinate is the genuine
coordinate derivative of the input polynomial. -/
theorem polynomial_coefficient_matrix_partial {I : Type} [Fintype I] [DecidableEq I]
    (p : ℕ) (f : MvPolynomial I ℝ) (hf : f.totalDegree ≤ 2 * p) (x : I → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (fun j => x j + t * (Pi.single i 1 : I → ℝ) j) f)
      (gradient (polynomialCoefficientMatrix p f hf) (homogeneousInput x) (some i)) 0 := by
  have h := objective_partial (polynomialCoefficientMatrix p f hf)
    (polynomial_coefficient_matrix_symmetric p f hf) (homogeneousInput x) (some i)
  convert h using 1
  funext t
  rw [← polynomial_coefficient_matrix_evaluates p f hf]
  congr 1
  funext j
  cases j with
  | none => simp [homogeneousInput, Pi.single_apply]
  | some j => simp [homogeneousInput, Pi.single_apply]

/-- Decoding the exact successful branch gives the signed gradient step for the
input polynomial, at every nonnegative branch parameter and positive tensor order. -/
theorem polynomial_dressed_step {I : Type} [Fintype I] [DecidableEq I]
    (p : ℕ) (hp : 0 < p) (f : MvPolynomial I ℝ) (hf : f.totalDegree ≤ 2 * p)
    (x : I → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ) (ascent : Bool) (i : I) :
    let A := polynomialCoefficientMatrix p f hf
    outputVector A x ξ ascent (some i) / outputVector A x ξ ascent none =
      ((x i + branchSign ascent * decodedRate A x ξ *
        deriv (fun t : ℝ => MvPolynomial.eval (fun j => x j + t * (Pi.single i 1 : I → ℝ) j) f) 0 : ℝ) : ℂ) := by
  dsimp only
  rw [outputVector_decode hp _ x ξ hξ ascent i,
    (polynomial_coefficient_matrix_partial p f hf x i).deriv]

/-- For a nonnegative branch parameter, the successful vector has positive mass,
its normalization has unit norm, and the coordinate ratio still decodes the
gradient step for the input polynomial. -/
theorem polynomial_normalized_dressed_step {I : Type} [Fintype I] [DecidableEq I]
    (p : ℕ) (hp : 0 < p) (f : MvPolynomial I ℝ) (hf : f.totalDegree ≤ 2 * p)
    (x : I → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ) (ascent : Bool) (i : I) :
    let A := polynomialCoefficientMatrix p f hf
    let v := outputVector A x ξ ascent
    let w := NormedSpace.normalize v
    0 < ‖v‖ ^ 2 ∧ ‖w‖ = 1 ∧
      w (some i) / w none =
        ((x i + branchSign ascent * decodedRate A x ξ *
          deriv (fun t : ℝ => MvPolynomial.eval (fun j => x j + t * (Pi.single i 1 : I → ℝ) j) f)
            0 : ℝ) : ℂ) := by
  let A := polynomialCoefficientMatrix p f hf
  let v := outputVector A x ξ ascent
  have hnone : v none ≠ 0 := by
    change outputVector A x ξ ascent none ≠ 0
    rw [outputVector_none, Complex.ofReal_ne_zero]
    exact mul_ne_zero (inv_ne_zero (by linarith)) (normalizer_pos x).ne'
  have hv : v ≠ 0 := fun he =>
    hnone (congrArg (fun w : EuclideanSpace ℂ (Option I) => w none) he)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨pow_pos hn _, NormedSpace.norm_normalize hv, ?_⟩
  change NormedSpace.normalize v (some i) / NormedSpace.normalize v none = _
  simp only [NormedSpace.normalize, PiLp.smul_apply, Complex.real_smul]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hn).ne')]
  exact polynomial_dressed_step p hp f hf x ξ hξ ascent i

end Qatlib.Papers.QGradient20
