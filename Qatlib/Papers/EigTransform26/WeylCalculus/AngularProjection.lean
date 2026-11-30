/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.EigTransform26.Representation.SourceModel
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.NoncommRing

/-!
# Exact Chebyshev angular projection

For [EigTransform26], Theorem 3.2 ([arXiv v1](https://arxiv.org/abs/2607.25812v1)),
the phase-weighted Chebyshev evaluation is a polynomial in the squared phase.
Its coefficients are ordered matrix products. Projecting its constant term gives
the exact power and polynomial formulas for arbitrary complex square matrices.
The angular pencil also recovers the numerical radius via its Euclidean
operator norms. The disk-algebra approximation and circuit construction are
separate analytic and implementation results.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Matrix Polynomial
open Qatlib.Papers.EigTransform26.Representation
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Qatlib.Papers.EigTransform26.WeylCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The polynomial in the squared phase representing twice the phase-weighted
Chebyshev evaluation, with matrix coefficients in their original multiplication order. -/
private def phasePolynomial (A : Matrix n n ℂ) : ℕ → Polynomial (Matrix n n ℂ)
  | 0 => 2
  | 1 => C A + C Aᴴ * X
  | m + 2 => (C A + C Aᴴ * X) * phasePolynomial A (m + 1) -
      X * phasePolynomial A m

/-- The phase polynomial has degree at most the Chebyshev index. -/
private theorem phasePolynomial_degree (A : Matrix n n ℂ) (m : ℕ) :
    (phasePolynomial A m).natDegree ≤ m := by
  have hlinear : (C A + C Aᴴ * X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (natDegree_mul_le_of_le (by simp : (C Aᴴ).natDegree ≤ 0)
      natDegree_X_le)
  induction m using Nat.twoStepInduction with
  | zero => simp [phasePolynomial]
  | one => exact hlinear
  | more m ih ih' =>
    rw [phasePolynomial]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le hlinear ih' |>.trans (by omega))
      (natDegree_mul_le_of_le natDegree_X_le ih |>.trans (by omega)))

/-- Evaluation at a scalar matrix preserves ordered matrix multiplication. -/
private def evalPhase (z : ℂ) : Polynomial (Matrix n n ℂ) →+* Matrix n n ℂ :=
  eval₂RingHom' (RingHom.id _) (algebraMap ℂ _ z)
    (fun B => (Algebra.commute_algebraMap_left z B).symm)

/-- Evaluation expands the phase polynomial as a bounded sum of its coefficients. -/
private theorem evalPhase_sum (p : Polynomial (Matrix n n ℂ)) (d : ℕ)
    (hd : p.natDegree < d) (z : ℂ) :
    evalPhase z p = ∑ k ∈ Finset.range d, z ^ k • p.coeff k := by
  change p.eval₂ (RingHom.id _) (algebraMap ℂ _ z) = _
  rw [eval₂_eq_sum_range' _ hd]
  apply Finset.sum_congr rfl
  intro k _
  rw [RingHom.id_apply, ← map_pow, (Algebra.commute_algebraMap_left (z ^ k) (p.coeff k)).symm.eq,
    ← Algebra.smul_def]

/-- Its constant coefficient is the ordered matrix power at positive index. -/
private theorem phasePolynomial_constant (A : Matrix n n ℂ) (m : ℕ) :
    (phasePolynomial A (m + 1)).coeff 0 = A ^ (m + 1) := by
  induction m with
  | zero => simp [phasePolynomial]
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 by omega, phasePolynomial]
    simp [mul_coeff_zero, ih, pow_succ']

omit [Fintype n] [DecidableEq n] in
/-- Multiplication by the unit phase removes the negative exponent from the angular matrix. -/
private theorem phase_angle (A : Matrix n n ℂ) (θ : ℝ) :
    (2 * Complex.exp ((θ : ℂ) * Complex.I)) •
      angleMatrix (hermitianPart A) (generatorPart A) θ =
      A + Complex.exp ((θ : ℂ) * Complex.I) ^ 2 • Aᴴ := by
  have he : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := Complex.exp_ofReal_mul_I θ
  have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by
    rw [_root_.mul_inv_rev, Complex.inv_I, div_eq_mul_inv]
  rw [angleMatrix, hermitianPart, generatorPart, hI, he]
  -- The phase weights the Hermitian and skew parts; entrywise this is a complex
  -- polynomial identity in the two scalars `A i j` and `(Aᴴ) i j`.
  have hA : (2 * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) *
        ((Real.cos θ : ℂ) * (2 : ℂ)⁻¹) +
      (2 * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) *
        ((Real.sin θ : ℂ) * (-Complex.I / 2)) = 1 := by
    linear_combination htrig - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have hH : (2 * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) *
        ((Real.cos θ : ℂ) * (2 : ℂ)⁻¹) -
      (2 * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) *
        ((Real.sin θ : ℂ) * (-Complex.I / 2)) =
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ 2 := by ring
  funext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.conjTranspose_apply]
  linear_combination A i j * hA + star (A j i) * hH

/-- The evaluated phase polynomial follows the phase-weighted Chebyshev recurrence. -/
private theorem evalPhase_phasePolynomial (A : Matrix n n ℂ) (θ : ℝ) (m : ℕ) :
    evalPhase (Complex.exp ((θ : ℂ) * Complex.I) ^ 2) (phasePolynomial A m) =
      (2 * Complex.exp ((θ : ℂ) * Complex.I) ^ m) •
        chebAngle (hermitianPart A) (generatorPart A) θ m := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let B := angleMatrix (hermitianPart A) (generatorPart A) θ
  have hlinear : evalPhase (u ^ 2) (C A + C Aᴴ * X) = (2 * u) • B := by
    simp only [map_add, map_mul]
    change eval₂ _ _ (C A) + eval₂ _ _ (C Aᴴ) * eval₂ _ _ X = _
    rw [eval₂_C, eval₂_C, eval₂_X, RingHom.id_apply, RingHom.id_apply,
      (Algebra.commute_algebraMap_left (u ^ 2) Aᴴ).symm.eq, ← Algebra.smul_def]
    exact (phase_angle A θ).symm
  have hrec (k : ℕ) : chebAngle (hermitianPart A) (generatorPart A) θ (k + 2) =
      (2 : ℂ) • (B * chebAngle (hermitianPart A) (generatorPart A) θ (k + 1)) -
        chebAngle (hermitianPart A) (generatorPart A) θ k := by
    simp only [chebAngle, chebT, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, Polynomial.Chebyshev.T_add_two, map_sub, map_mul, map_ofNat, aeval_X]
    change (2 : Matrix n n ℂ) * B * _ - _ = _
    rw [mul_assoc, ← map_ofNat (algebraMap ℂ (Matrix n n ℂ)),
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  change evalPhase (u ^ 2) (phasePolynomial A m) = _
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [phasePolynomial, chebAngle, chebT, map_ofNat, Algebra.smul_def, mul_one]
  | one => simpa [phasePolynomial, chebAngle, chebT, B, u] using hlinear
  | more k ih ih' =>
    rw [phasePolynomial, map_sub, map_mul, map_mul, hlinear, ih, ih', hrec]
    change _ - eval₂ (RingHom.id (Matrix n n ℂ))
      (algebraMap ℂ (Matrix n n ℂ) (u ^ 2)) (X : Polynomial (Matrix n n ℂ)) * _ = _
    rw [eval₂_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc (u ^ 2) (1 : Matrix n n ℂ),
      one_mul, smul_mul_smul_comm, smul_sub, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring

/-- A full period of a nonconstant Fourier mode on the half-circle grid sums to zero. -/
private theorem sum_phase_grid (N k : ℕ) (hk : k < N) :
    ∑ j ∈ Finset.range N, (Complex.exp
      (((Real.pi * j / N : ℝ) : ℂ) * Complex.I) ^ 2) ^ k =
      if k = 0 then (N : ℂ) else 0 := by
  by_cases hzero : k = 0
  · simp [hzero]
  rw [ite_eq_right hzero]
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by omega)
  have hne : ζ ^ k ≠ 1 := by
    intro he
    exact hzero (Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one k he) hk)
  have hr : (ζ ^ k) ^ N = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  calc
    _ = ∑ j ∈ Finset.range N, (ζ ^ k) ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← pow_mul, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ = 0 := by
      apply (mul_left_cancel₀ (sub_ne_zero.mpr hne) : (ζ ^ k - 1) * _ = _ → _)
      rw [mul_geom_sum, hr, sub_self, mul_zero]

/-- The exact discrete part of [EigTransform26], Theorem 3.2. Any grid size
strictly greater than the positive power suffices, including for nonnormal matrices. -/
theorem pow_eq_discrete_chebyshev_projection (A : Matrix n n ℂ)
    {m N : ℕ} (hm : 0 < m) (hN : m < N) :
    A ^ m = (2 / (N : ℂ)) • ∑ j ∈ Finset.range N,
      Complex.exp (((Real.pi * j / N : ℝ) : ℂ) * Complex.I) ^ m •
        chebAngle (hermitianPart A) (generatorPart A) (Real.pi * j / N) m := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let p := phasePolynomial A m
  have hc : p.coeff 0 = A ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact phasePolynomial_constant A k
  have hsum : (∑ j ∈ Finset.range N,
      evalPhase (Complex.exp (((Real.pi * j / N : ℝ) : ℂ) * Complex.I) ^ 2) p) =
      (N : ℂ) • A ^ m := by
    simp only [evalPhase_sum p N ((phasePolynomial_degree A m).trans_lt hN)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    calc
      _ = ∑ k ∈ Finset.range N, (if k = 0 then (N : ℂ) else 0) • p.coeff k := by
        exact Finset.sum_congr rfl fun k hk => by rw [sum_phase_grid N k (Finset.mem_range.1 hk)]
      _ = _ := by
        rw [Finset.sum_eq_single 0]
        · simp [hc]
        · intro k _ hk
          simp [hk]
        · intro h
          exact (h (Finset.mem_range.2 (by omega))).elim
  simp_rw [p, evalPhase_phasePolynomial, mul_smul, ← Finset.smul_sum] at hsum
  calc
    A ^ m = (N : ℂ)⁻¹ • ((N : ℂ) • A ^ m) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := by rw [← hsum, smul_smul, div_eq_mul_inv, mul_comm]

/-- The nonconstant even Fourier modes integrate to zero over the half-circle. -/
private theorem integral_phase (k : ℕ) :
    (∫ θ : ℝ in 0..Real.pi, (Complex.exp ((θ : ℂ) * Complex.I) ^ 2) ^ k) =
      if k = 0 then (Real.pi : ℂ) else 0 := by
  by_cases h : k = 0
  · simp [h]
  rw [ite_eq_right h]
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast h
  have he (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I) ^ 2) ^ k =
      Complex.exp ((2 * Complex.I * (k : ℂ)) * (θ : ℂ)) := by
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex (by exact mul_ne_zero (by simp) hk)]
  have hp : (2 * Complex.I * (k : ℂ)) * (Real.pi : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [hp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  simp

/-- The integral part of [EigTransform26], Theorem 3.2. The half-circle
integral selects the same ordered power as the exact discrete projection. -/
theorem pow_eq_integral_chebyshev_projection (A : Matrix n n ℂ)
    {m : ℕ} (hm : 0 < m) :
    A ^ m = (2 / (Real.pi : ℂ)) • (∫ θ : ℝ in 0..Real.pi,
      Complex.exp ((θ : ℂ) * Complex.I) ^ m •
        chebAngle (hermitianPart A) (generatorPart A) θ m) := by
  let p := phasePolynomial A m
  have hc : p.coeff 0 = A ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact phasePolynomial_constant A k
  have hi : (∫ θ : ℝ in 0..Real.pi,
      evalPhase (Complex.exp ((θ : ℂ) * Complex.I) ^ 2) p) = (Real.pi : ℂ) • A ^ m := by
    simp only [evalPhase_sum p (m + 1) (Nat.lt_succ_of_le (phasePolynomial_degree A m))]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_smul_const, integral_phase]
      rw [Finset.sum_eq_single 0]
      · simp [hc]
      · intro k _ hk
        simp [hk]
      · simp
    · intro k _
      exact (by fun_prop : Continuous (fun θ : ℝ =>
        (Complex.exp ((θ : ℂ) * Complex.I) ^ 2) ^ k • p.coeff k)).intervalIntegrable _ _
  simp_rw [p, evalPhase_phasePolynomial, mul_smul] at hi
  rw [intervalIntegral.integral_smul] at hi
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc
    A ^ m = (Real.pi : ℂ)⁻¹ • ((Real.pi : ℂ) • A ^ m) := by
      rw [smul_smul, inv_mul_cancel₀ hpi, one_smul]
    _ = _ := by rw [← hi, smul_smul, div_eq_mul_inv, mul_comm]

/-- The exact angular realization of [EigTransform26], Theorem 4.1,
equation (4.4), for any finite coefficient sequence. This applies to a
Faber truncation after writing it in the monomial basis. -/
theorem polynomial_eq_discrete_chebyshev_projection (A : Matrix n n ℂ)
    (a : ℕ → ℂ) {d N : ℕ} (hN : d < N) :
    a 0 • (1 : Matrix n n ℂ) + ∑ m ∈ Finset.range d, a (m + 1) • A ^ (m + 1) =
      (N : ℂ)⁻¹ • ∑ j ∈ Finset.range N,
        (a 0 • (1 : Matrix n n ℂ) + ∑ m ∈ Finset.range d,
          (2 * a (m + 1) * Complex.exp (((Real.pi * j / N : ℝ) : ℂ) * Complex.I) ^ (m + 1)) •
            chebAngle (hermitianPart A) (generatorPart A) (Real.pi * j / N) (m + 1)) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Finset.sum_add_distrib, smul_add]
  congr 1
  · rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  · rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmd := Finset.mem_range.1 hm
    rw [pow_eq_discrete_chebyshev_projection A (by omega) (by omega : m + 1 < N),
      smul_smul, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring

/-- The quadratic form of the angular matrix is the real part of the rotated
quadratic form of the original matrix, in the Euclidean inner product. -/
private theorem angle_inner (A : Matrix n n ℂ) (θ : ℝ) (x : EuclideanSpace ℂ n) :
    ⟪x, toEuclideanCLM (n := n) (𝕜 := ℂ) (angleMatrix (hermitianPart A) (generatorPart A) θ) x⟫_ℂ =
      (((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * ⟪x, toEuclideanCLM (n := n) (𝕜 := ℂ) A x⟫_ℂ).re : ℂ) := by
  set q := ⟪x, toEuclideanCLM (n := n) (𝕜 := ℂ) A x⟫_ℂ with hq
  have hu0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hconj : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    rw [← Complex.exp_conj, map_mul (starRingEnd ℂ), Complex.conj_ofReal, Complex.conj_I, mul_neg]
    exact Complex.exp_neg _
  have hA : ⟪x, toEuclideanCLM (n := n) (𝕜 := ℂ) Aᴴ x⟫_ℂ = star q := by
    rw [← star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  have h := congrArg
    (fun M : Matrix n n ℂ => ⟪x, toEuclideanCLM (n := n) (𝕜 := ℂ) M x⟫_ℂ) (phase_angle A θ)
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    inner_add_right, inner_smul_right, hA] at h
  rw [← hq] at h
  rw [Complex.re_eq_add_conj, map_mul (starRingEnd ℂ), Complex.conj_inv, hconj, inv_inv]
  show _ = ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * q +
    Complex.exp ((θ : ℂ) * Complex.I) * star q) / 2
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num) hu0) :
    (2 * Complex.exp ((θ : ℂ) * Complex.I)) * _ = _ → _)
  rw [h]
  field_simp

/-- Hermitian matrices realize their norm as the supremum of absolute
Euclidean Rayleigh quotients. The angular forms are real at every vector. -/
private theorem angle_symmetric (A : Matrix n n ℂ) (θ : ℝ) :
    (toEuclideanCLM (n := n) (𝕜 := ℂ) (angleMatrix (hermitianPart A) (generatorPart A) θ)).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro x
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_conj_symm x (toEuclideanCLM (n := n) (𝕜 := ℂ)
      (angleMatrix (hermitianPart A) (generatorPart A) θ) x), angle_inner A θ x,
    ← inner_conj_symm (toEuclideanCLM (n := n) (𝕜 := ℂ)
      (angleMatrix (hermitianPart A) (generatorPart A) θ) x) x,
    angle_inner A θ x]
  simp only [Complex.conj_ofReal]

/-- A unit Euclidean vector produces a member of the set defining the
numerical radius, and every member comes from such a vector. -/
private theorem numericalRadius_eq (A : Matrix n n ℂ) :
    numericalRadius A =
      sSup {r : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
        r = ‖⟪x, toEuclideanCLM (n := n) (𝕜 := ℂ) A x⟫_ℂ‖} := by
  rw [numericalRadius]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨WithLp.toLp 2 x, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simpa using hx
    · rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨WithLp.ofLp x, ?_, ?_⟩
    · show (∑ i, ‖x i‖ ^ 2) = 1
      rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]

/-- The numerical radius is the supremum of the Euclidean operator norms
of the Hermitian angle matrices on the closed half-circle
([EigTransform26], Lemma 3.1). -/
theorem sSup_angle_norm_eq_numerical_radius (A : Matrix n n ℂ) :
    sSup ((fun θ => ‖angleMatrix (hermitianPart A) (generatorPart A) θ‖) ''
      Set.Icc 0 Real.pi) = numericalRadius A := by
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  let X := fun θ => toEuclideanCLM (n := n) (𝕜 := ℂ) (angleMatrix (hermitianPart A) (generatorPart A) θ)
  let S := {r : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ r = ‖⟪x, T x⟫_ℂ‖}
  rw [numericalRadius_eq A]
  change sSup ((fun θ => ‖X θ‖) '' Set.Icc 0 Real.pi) = sSup S
  have hS : BddAbove S := by
    refine ⟨‖T‖, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    calc
      ‖⟪x, T x⟫_ℂ‖ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
      _ ≤ ‖T‖ := by simpa [hx] using T.le_opNorm x
  have hS0 : 0 ≤ sSup S := Real.sSup_nonneg (by rintro r ⟨x, hx, rfl⟩; positivity)
  have hupper (θ : ℝ) : ‖X θ‖ ≤ sSup S := by
    rw [(X θ).norm_eq_iSup_rayleighQuotient (angle_symmetric A θ)]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · rw [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      exact hS0
    · have hx0 : (‖x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hx
      obtain ⟨c, hc, hy⟩ : ∃ c : ℂ, c ≠ 0 ∧ ‖c • x‖ = 1 :=
        ⟨_, inv_ne_zero (Complex.ofReal_ne_zero.mpr hx0), norm_smul_inv_norm hx⟩
      rw [← (X θ).rayleigh_smul x hc]
      simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        hy, one_pow, div_one]
      rw [← inner_conj_symm, RCLike.conj_re, angle_inner A θ]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one, one_mul]
      exact le_csSup hS ⟨_, hy, rfl⟩
  have hY : BddAbove ((fun θ => ‖X θ‖) '' Set.Icc 0 Real.pi) :=
    ⟨sSup S, by rintro _ ⟨θ, _, rfl⟩; exact hupper θ⟩
  have hY0 : 0 ≤ sSup ((fun θ => ‖X θ‖) '' Set.Icc 0 Real.pi) :=
    (norm_nonneg (X 0)).trans (le_csSup hY ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩)
  apply le_antisymm
  · exact csSup_le ⟨_, 0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩
      (by rintro _ ⟨θ, _, rfl⟩; exact hupper θ)
  · refine Real.sSup_le ?_ hY0
    rintro r ⟨x, hx, rfl⟩
    have hbound (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
        |((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * ⟪x, T x⟫_ℂ).re| ≤
          sSup ((fun θ => ‖X θ‖) '' Set.Icc 0 Real.pi) := by
      have hnorm : ‖⟪x, X θ x⟫_ℂ‖ ≤ ‖X θ‖ := by
        refine (norm_inner_le_norm x (X θ x)).trans ?_
        simpa [hx] using (X θ).le_opNorm x
      rw [angle_inner A θ x, Complex.norm_real] at hnorm
      exact hnorm.trans (le_csSup hY ⟨θ, hθ, rfl⟩)
    -- Rotating by the polar phase of the numerical value exposes its modulus.
    have hpolar : ∀ a : ℝ, Complex.arg (⟪x, T x⟫_ℂ) = a →
        ((Complex.exp ((a : ℂ) * Complex.I))⁻¹ * ⟪x, T x⟫_ℂ).re = ‖⟪x, T x⟫_ℂ‖ := by
      intro a ha
      have hp : ((‖⟪x, T x⟫_ℂ‖ : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I) =
          ⟪x, T x⟫_ℂ := by
        have h := Complex.norm_mul_exp_arg_mul_I (⟪x, T x⟫_ℂ)
        rw [ha] at h
        exact h
      have hq : (Complex.exp ((a : ℂ) * Complex.I))⁻¹ * ⟪x, T x⟫_ℂ =
          ((‖⟪x, T x⟫_ℂ‖ : ℝ) : ℂ) := by
        refine mul_left_cancel₀ (Complex.exp_ne_zero ((a : ℂ) * Complex.I)) ?_
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
        exact hp.symm.trans (mul_comm _ _)
      rw [hq, Complex.ofReal_re]
    by_cases ha : 0 ≤ Complex.arg (⟪x, T x⟫_ℂ)
    · have h := hbound (Complex.arg (⟪x, T x⟫_ℂ)) ⟨ha, Complex.arg_le_pi _⟩
      rw [hpolar _ rfl, abs_of_nonneg (norm_nonneg _)] at h
      exact h
    · have hθ : Complex.arg (⟪x, T x⟫_ℂ) + Real.pi ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [Complex.neg_pi_lt_arg (⟪x, T x⟫_ℂ)], by linarith⟩
      have he : Complex.exp (((Complex.arg (⟪x, T x⟫_ℂ) + Real.pi : ℝ) : ℂ) * Complex.I) =
          -Complex.exp (((Complex.arg (⟪x, T x⟫_ℂ) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      have h := hbound _ hθ
      rw [he, ← neg_inv, neg_mul, Complex.neg_re, abs_neg, hpolar _ rfl,
        abs_of_nonneg (norm_nonneg _)] at h
      exact h

/-- A numerical-radius contraction has contractive angular matrices, and
conversely, as in [EigTransform26], Lemma 3.1. The bound one is uniform in the angle. -/
theorem numerical_radius_le_one_iff_angle_norm_le_one (A : Matrix n n ℂ) :
    numericalRadius A ≤ 1 ↔ ∀ θ ∈ Set.Icc 0 Real.pi,
      ‖angleMatrix (hermitianPart A) (generatorPart A) θ‖ ≤ 1 := by
  have hf : Continuous (fun θ => ‖angleMatrix (hermitianPart A) (generatorPart A) θ‖) := by
    unfold angleMatrix
    fun_prop
  rw [← sSup_angle_norm_eq_numerical_radius]
  constructor
  · intro h θ hθ
    exact (le_csSup (isCompact_Icc.image hf).bddAbove ⟨θ, hθ, rfl⟩).trans h
  · intro h
    exact csSup_le ⟨_, 0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩
      (by rintro _ ⟨θ, hθ, rfl⟩; exact h θ hθ)

end Qatlib.Papers.EigTransform26.WeylCalculus
