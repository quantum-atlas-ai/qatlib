/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Qatlib.Concepts.Math.Analysis.LaurentPolys.CircleComplement

@[expose] public section

/-!
# Polynomial signal factorization

A word of two-dimensional special unitary rotations and copies of the signal
`diag(z, 1)` acts on the first basis vector. Factoring its desired polynomial column
peels off one signal at a time. The degree bound is a query count, so the factorization
also handles vanishing leading coefficients and constant polynomials.

The existence of the complementary polynomial is supplied by
`Qatlib.Concepts.LaurentPolys.CircleComplement.circle_complement_zero_margin_exists`.
See [ClaudonPiquemalMonmarche2025], Theorem 1 and Supplementary Theorems 3–4
([arXiv](https://arxiv.org/abs/2501.05868v2)).
-/

namespace Qatlib.Concepts.PolynomialCalc.RegularQet.SignalFactorization

open Polynomial Matrix
open scoped BigOperators

/-- The two complex entries of the first column of a special unitary rotation. -/
structure Rotation where
  a : ℂ
  b : ℂ
  normalized : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1

/-- The special unitary matrix with first column `(a,b)`. -/
def Rotation.matrix (r : Rotation) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![r.a, -star r.b; r.b, star r.a]

/-- Complex conjugate multiplication gives the squared modulus. -/
private theorem mul_star_eq_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Each rotation times its conjugate transpose is the identity. -/
theorem Rotation.matrix_unitary (r : Rotation) : r.matrix * r.matrixᴴ = 1 := by
  have h : r.a * star r.a + r.b * star r.b = 1 := by
    simp only [mul_star_eq_sq, ← Complex.ofReal_add, r.normalized, Complex.ofReal_one]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Rotation.matrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp only [starRingEnd_apply] <;>
    first | simpa only [mul_comm, add_comm] using h | ring

/-- The rotations have determinant one, so the word uses special unitary gates. -/
theorem Rotation.det_matrix (r : Rotation) : Matrix.det r.matrix = 1 := by
  rw [Rotation.matrix, Matrix.det_fin_two_of]
  simp only [neg_mul, sub_neg_eq_add, mul_comm (star r.b), mul_star_eq_sq,
    ← Complex.ofReal_add, r.normalized, Complex.ofReal_one]

/-- Applying the adjoint of a rotation preserves the squared Euclidean length of a column. -/
private theorem rotated_norm (r : Rotation) (x y : ℂ) :
    ‖star r.a * x + star r.b * y‖ ^ 2 + ‖-r.b * x + r.a * y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, ← mul_star_eq_sq, star_add, star_mul', star_star, star_neg]
  have h : r.a * star r.a + r.b * star r.b = 1 := by
    simp only [mul_star_eq_sq, ← Complex.ofReal_add, r.normalized, Complex.ofReal_one]
  linear_combination (x * star x + y * star y) * h

/-- A signal word with exactly `n` signal occurrences and `n + 1` rotations. -/
inductive Word : ℕ → Type where
  | rotation (r : Rotation) : Word 0
  | step {n : ℕ} (r : Rotation) (w : Word n) : Word (n + 1)

/-- The polynomial matrix of a word, with one factor `diag(X,1)` per step. -/
noncomputable def Word.polynomialMatrix {n : ℕ} (w : Word n) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  match w with
  | .rotation r => r.matrix.map C
  | .step r prev => r.matrix.map C * !![X, 0; 0, 1] * prev.polynomialMatrix

/-- Two polynomials agreeing on the unit circle are identical. -/
private theorem eq_of_circle_eval_eq (P Q : Polynomial ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = Q.eval z) : P = Q := by
  apply P.eq_of_infinite_eval_eq Q
  have hI : (Set.Ico 0 (2 * Real.pi)).Infinite :=
    Set.Ico_infinite (mul_pos (by norm_num) Real.pi_pos)
  have hinj : Set.InjOn (circleMap 0 1) (Set.Ico 0 (2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' one_ne_zero (by rw [sub_zero])
  apply ((Set.infinite_image_iff hinj).2 hI).mono
  rintro _ ⟨x, -, rfl⟩
  exact h _ (by simp)

/-- Reversing conjugated coefficients, with padding to degree `n`, evaluates on the circle
to the conjugated value times `z^n`. -/
private theorem eval_reflect_conj (P : Polynomial ℂ) (n : ℕ) (hp : P.natDegree ≤ n)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ((P.map (starRingEnd ℂ)).reflect n).eval z = star (P.eval z) * z ^ n := by
  have hz0 : z ≠ 0 := by intro e; simp [e] at hz
  have hs : z * star z = 1 := by
    rw [mul_star_eq_sq, hz]
    norm_num
  have hs' : z⁻¹ = star z := (eq_inv_of_mul_eq_one_right hs).symm
  have hd : ((P.map (starRingEnd ℂ)).reflect n).natDegree ≤ n :=
    natDegree_reflect_le.trans (max_le le_rfl (natDegree_map_le.trans hp))
  let _ : Invertible z := invertibleOfNonzero hz0
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z n ((P.map (starRingEnd ℂ)).reflect n) hd
  simp only [reflect_reflect, eval₂_id, invOf_eq_inv, hs'] at he
  have hm : (P.map (starRingEnd ℂ)).eval (star z) = star (P.eval z) :=
    eval_map_apply (p := P) (starRingEnd ℂ) z
  calc
    _ = (P.map (starRingEnd ℂ)).eval (star z) * z ^ n := he.symm
    _ = _ := by rw [hm]

/-- Clearing negative powers in a unit-norm polynomial column gives a polynomial identity. -/
private theorem column_identity (P Q : Polynomial ℂ) (n : ℕ)
    (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) :
    P * (P.map (starRingEnd ℂ)).reflect n + Q * (Q.map (starRingEnd ℂ)).reflect n = X ^ n := by
  apply eq_of_circle_eval_eq
  intro z hz
  simp only [eval_add, eval_mul, eval_reflect_conj _ _ hp z hz, eval_reflect_conj _ _ hq z hz,
    eval_pow, eval_X, ← mul_assoc, ← add_mul, mul_star_eq_sq, ← Complex.ofReal_add, h z hz,
    Complex.ofReal_one, one_mul]

/-- The constant and highest coefficient vectors of a positive-length unit-norm column
are orthogonal, including when either vector vanishes. -/
private theorem endpoint_orthogonal (P Q : Polynomial ℂ) (n : ℕ) (hn : 0 < n)
    (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) :
    star (P.coeff n) * P.coeff 0 + star (Q.coeff n) * Q.coeff 0 = 0 := by
  have he := congrArg (fun S : Polynomial ℂ => S.coeff 0) (column_identity P Q n hp hq h)
  simpa [coeff_add, mul_coeff_zero, coeff_reflect, revAt_zero, coeff_map, coeff_X_pow,
    Nat.ne_of_lt hn, mul_comm] using he

/-- The squared coefficient norm of a polynomial bounded by one on the unit circle
is at most one, with coefficients padded to the given degree bound. -/
theorem sum_sq_norm_coeff_le_one (P : Polynomial ℂ) (n : ℕ) (hp : P.natDegree ≤ n)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 ≤ 1 := by
  obtain ⟨Q, hq, hc⟩ :=
    Qatlib.Concepts.LaurentPolys.CircleComplement.circle_complement_zero_margin_exists P n hp h
  have aux (S : Polynomial ℂ) :
      (S * (S.map (starRingEnd ℂ)).reflect n).coeff n =
        ((∑ k ∈ Finset.range (n + 1), ‖S.coeff k‖ ^ 2 : ℝ) : ℂ) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun x => S.coeff x.1 * ((S.map (starRingEnd ℂ)).reflect n).coeff x.2) n,
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk', coeff_map,
      starRingEnd_apply, mul_star_eq_sq]
  have hcoeff : ((X : Polynomial ℂ) ^ n).coeff n = 1 := by simp [coeff_X_pow]
  have he := congrArg (fun S : Polynomial ℂ => S.coeff n) (column_identity P Q n hp hq hc)
  simp only [coeff_add, aux, hcoeff] at he
  have hr := congrArg Complex.re he
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hr
  linarith [Finset.sum_nonneg (fun (k : ℕ) (_ : k ∈ Finset.range (n + 1)) =>
    sq_nonneg ‖Q.coeff k‖)]

/-- A real scalar is fixed by complex conjugation. -/
private theorem star_real (t : ℝ) : star (t : ℂ) = (t : ℂ) :=
  Complex.conj_ofReal t

/-- A pair of complex numbers defines a unit column after division by its Euclidean length. -/
private theorem div_length_normalized (x y : ℂ) (h : x ≠ 0 ∨ y ≠ 0) :
    let t := Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2)
    0 < t ∧ ‖x / (t : ℂ)‖ ^ 2 + ‖y / (t : ℂ)‖ ^ 2 = 1 := by
  have hs : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rcases h with hx | hy
    · positivity
    · positivity
  dsimp
  refine ⟨Real.sqrt_pos.2 hs, ?_⟩
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, ← add_div, Real.sq_sqrt hs.le, div_self hs.ne']

/-- The adjoint of a rotation can send orthogonal endpoint vectors to opposite coordinate lines. -/
private theorem exists_endpoint_rotation (x y u v : ℂ)
    (h : star u * x + star v * y = 0) :
    ∃ r : Rotation, star r.a * x + star r.b * y = 0 ∧ -r.b * u + r.a * v = 0 := by
  by_cases htop : u ≠ 0 ∨ v ≠ 0
  · let t := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
    obtain ⟨_, ht⟩ := div_length_normalized u v htop
    refine ⟨⟨u / (t : ℂ), v / (t : ℂ), ht⟩, ?_, ?_⟩
    · simp only [star_div₀, star_real]
      linear_combination (t : ℂ)⁻¹ * h
    · ring
  · push Not at htop
    obtain ⟨rfl, rfl⟩ := htop
    by_cases hzero : -star y ≠ 0 ∨ star x ≠ 0
    · let t := Real.sqrt (‖-star y‖ ^ 2 + ‖star x‖ ^ 2)
      obtain ⟨_, ht⟩ := div_length_normalized (-star y) (star x) hzero
      refine ⟨⟨-star y / (t : ℂ), star x / (t : ℂ), ht⟩, ?_, by simp⟩
      simp only [star_div₀, star_neg, star_star, star_real]
      ring
    · push Not at hzero
      have hx : x = 0 := star_eq_zero.mp hzero.2
      have hy : y = 0 := star_eq_zero.mp (neg_eq_zero.mp hzero.1)
      exact ⟨⟨1, 0, by simp⟩, by simp [hx, hy], by simp⟩

/-- Every unit-norm polynomial column of degree at most `n` is the first column
of a word with `n` signals. -/
theorem exists_word_of_complement (n : ℕ) (P Q : Polynomial ℂ)
    (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) :
    ∃ w : Word n, w.polynomialMatrix 0 0 = P ∧ w.polynomialMatrix 1 0 = Q := by
  induction n generalizing P Q with
  | zero =>
    have hP := eq_C_of_natDegree_le_zero hp
    have hQ := eq_C_of_natDegree_le_zero hq
    have hn := h 1 (by simp)
    rw [hP, hQ] at hn ⊢
    simp only [eval_C] at hn
    exact ⟨.rotation ⟨_, _, hn⟩, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨r, h0, htop⟩ := exists_endpoint_rotation _ _ _ _
      (endpoint_orthogonal P Q (n + 1) (Nat.succ_pos _) hp hq h)
    let F := C (star r.a) * P + C (star r.b) * Q
    let G := -C r.b * P + C r.a * Q
    have hF0 : F.coeff 0 = 0 := by simpa [F] using h0
    have hF : F.natDegree ≤ n + 1 :=
      natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hp)
        ((natDegree_C_mul_le _ _).trans hq)
    have hG' : G.natDegree ≤ n + 1 := by
      dsimp [G]
      rw [← map_neg C]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hp)
        ((natDegree_C_mul_le _ _).trans hq)
    have hGtop : G.coeff (n + 1) = 0 := by
      simpa [G, neg_mul] using htop
    have hG : G.natDegree ≤ n := by
      by_contra! hn
      have he : G.natDegree = n + 1 := by omega
      have hg : G ≠ 0 := by intro hg; simp [hg] at hn
      exact (leadingCoeff_ne_zero.mpr hg) (by simpa [leadingCoeff, he] using hGtop)
    have hFX : X * F.divX = F := by
      simpa [hF0] using X_mul_divX_add F
    obtain ⟨w, hwP, hwQ⟩ := ih F.divX G
      (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) hG (by
        intro z hz
        have he := congrArg (Polynomial.eval z) hFX
        simp only [eval_mul, eval_X] at he
        have he' : ‖F.eval z‖ = ‖F.divX.eval z‖ := by rw [← he, norm_mul, hz, one_mul]
        rw [← he']
        simpa [F, G] using (rotated_norm r (P.eval z) (Q.eval z)).trans (h z hz))
    have hr : C (r.a * star r.a + r.b * star r.b) = 1 := by
      simp only [mul_star_eq_sq, ← Complex.ofReal_add, r.normalized, Complex.ofReal_one, map_one]
    simp only [map_add, map_mul] at hr
    refine ⟨.step r w, ?_, ?_⟩
    · simp [Word.polynomialMatrix, Matrix.mul_apply, Fin.sum_univ_two, Rotation.matrix, hwP,
        hwQ, mul_assoc]
      simp only [starRingEnd_apply]
      rw [hFX]
      dsimp only [F, G]
      linear_combination P * hr
    · simp [Word.polynomialMatrix, Matrix.mul_apply, Fin.sum_univ_two, Rotation.matrix, hwP,
        hwQ, mul_assoc]
      simp only [starRingEnd_apply]
      rw [hFX]
      dsimp only [F, G]
      linear_combination Q * hr

/-- A complex polynomial bounded by one on the unit circle is the first entry
of an actual special unitary rotation word with one signal per degree slot. -/
theorem exists_signal_word (n : ℕ) (P : Polynomial ℂ) (hp : P.natDegree ≤ n)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    ∃ w : Word n, w.polynomialMatrix 0 0 = P := by
  obtain ⟨Q, hq, hc⟩ :=
    Qatlib.Concepts.LaurentPolys.CircleComplement.circle_complement_zero_margin_exists P n hp h
  obtain ⟨w, hw, _⟩ := exists_word_of_complement n P Q hp hq hc
  exact ⟨w, hw⟩

end Qatlib.Concepts.PolynomialCalc.RegularQet.SignalFactorization
