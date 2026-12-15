/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Gaussian second moments in Raz–Tal Forrelation

The paper's Walsh–Hadamard entries agree with the existing register Hadamard
matrix. Its column orthogonality factors the source covariance as a Gram
matrix. This yields the singleton cross-moment and the untruncated score mean
under the actual multivariate Gaussian used in the paper model.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Matrix
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

variable {n : ℕ}

/-- The parity sign equals the product of the one-coordinate signs. -/
private theorem had_sign_product (i j : Idx n) :
    ((hadSign i j : ℝ) : ℂ) = ∏ k, if i k && j k then (-1 : ℂ) else 1 := by
  classical
  have h := Finset.prod_filter (s := (Finset.univ : Finset (Fin n)))
    (fun k => (i k && j k) = true) (fun _ => (-1 : ℂ))
  rw [← h, Finset.prod_const, neg_one_pow_eq_ite]
  unfold hadSign
  split_ifs <;> norm_num

/-- The square root of the register size is a power of the qubit normalization. -/
private theorem root_size (n : ℕ) : Real.sqrt (N n : ℝ) = Real.sqrt 2 ^ n := by
  unfold N
  push_cast
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- The normalized source Walsh entry agrees with the register Hadamard gate. -/
theorem had_entry_complex (i j : Idx n) :
    ((hadEntry i j : ℝ) : ℂ) = HadamardN n i j := by
  rw [hadEntry, Complex.ofReal_mul, Complex.ofReal_inv, root_size,
    Complex.ofReal_pow, hadamardN_apply, had_sign_product, ← inv_pow, mul_comm]

/-- The source Walsh kernel is symmetric. -/
private theorem had_entry_symm (i j : Idx n) : hadEntry i j = hadEntry j i := by
  simp [hadEntry, hadSign, Bool.and_comm]

/-- Each normalized Walsh entry has square equal to the reciprocal register size. -/
private theorem had_entry_sq (i j : Idx n) : hadEntry i j ^ 2 = (N n : ℝ)⁻¹ := by
  have hN : (0 : ℝ) ≤ N n := by positivity
  have hs : hadSign i j ^ 2 = 1 := by unfold hadSign; split_ifs <;> norm_num
  rw [hadEntry, mul_pow, hs, one_mul, inv_pow, Real.sq_sqrt hN]

/-- The real columns of the source Walsh matrix are orthonormal. -/
private theorem had_entry_columns (i j : Idx n) :
    (∑ k : Idx n, hadEntry k i * hadEntry k j) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun
    ((Matrix.mem_unitaryGroup_iff').mp (hadamardN_unitary n)) i) j
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ← had_entry_complex, RCLike.star_def, Complex.conj_ofReal, Matrix.one_apply] at h
  apply Complex.ofReal_injective
  by_cases hij : i = j <;>
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, hij] using h

/-- Nonnegative scaling of the source block covariance is positive semidefinite. -/
theorem model_covariance_psd {ε : ℝ} (hε : 0 ≤ ε) :
    (forrelCov n ε).PosSemidef := by
  classical
  let e (i : Idx n) : Idx n → ℝ := Pi.single (M := fun _ : Idx n => ℝ) i 1
  let B : Matrix (Idx n) (PIdx n) ℝ :=
    fun k p => match p with
      | .inl i => e i k
      | .inr j => hadEntry k j
  have hg : forrelCov n ε = ε • (Bᴴ * B) := by
    ext p q
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial]
    cases p with
    | inl i =>
        cases q with
        | inl j =>
          change (if i = j then ε else 0) =
            ε * ∑ k, e i k * e j k
          rw [show (∑ k, e i k * e j k) =
            e i ⬝ᵥ e j from rfl, show e i = Pi.single i (1 : ℝ) from rfl, single_dotProduct]
          by_cases hij : i = j <;> simp [e, hij]
        | inr j =>
          change ε * hadEntry i j = ε * ∑ k, e i k * hadEntry k j
          rw [show (∑ k, e i k * hadEntry k j) =
            e i ⬝ᵥ (fun k => hadEntry k j) from rfl,
            show e i = Pi.single i (1 : ℝ) from rfl, single_dotProduct, one_mul]
    | inr i =>
        cases q with
        | inl j =>
          change ε * hadEntry i j = ε * ∑ k, hadEntry k i * e j k
          rw [show (∑ k, hadEntry k i * e j k) =
            (fun k => hadEntry k i) ⬝ᵥ e j from rfl,
            show e j = Pi.single j (1 : ℝ) from rfl, dotProduct_single,
            mul_one, had_entry_symm i j]
        | inr j =>
          change (if i = j then ε else 0) =
            ε * ∑ k, hadEntry k i * hadEntry k j
          rw [had_entry_columns]
          split_ifs <;> simp
  rw [hg]
  exact (Matrix.posSemidef_conjTranspose_mul_self B).smul hε

/-- A second coordinate moment of the centered Gaussian is its covariance entry. -/
theorem entry_second {ε : ℝ} (h : (forrelCov n ε).PosSemidef) (i j : PIdx n) :
    (∫ z : EuclideanSpace ℝ (PIdx n), z i * z j ∂(gaussianForrelation n ε)) =
      forrelCov n ε i j := by
  let L (k : PIdx n) : EuclideanSpace ℝ (PIdx n) →L[ℝ] ℝ :=
    EuclideanSpace.proj k
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (PIdx n)) (forrelCov n ε)
  have hLp (k : PIdx n) : MemLp (fun z : EuclideanSpace ℝ (PIdx n) => z k) 2 G :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp (L k)
  have hMean (k : PIdx n) : (∫ z : EuclideanSpace ℝ (PIdx n), z k ∂G) = 0 := by
    change (∫ z, L k (id z) ∂G) = 0
    rw [(L k).integral_comp_comm IsGaussian.integrable_id]
    change L k (∫ z, z ∂multivariateGaussian 0 (forrelCov n ε)) = 0
    rw [integral_id_multivariateGaussian, map_zero]
  change (∫ z : EuclideanSpace ℝ (PIdx n), z i * z j ∂G) = _
  have hc : cov[fun z : EuclideanSpace ℝ (PIdx n) => z i,
      fun z : EuclideanSpace ℝ (PIdx n) => z j; G] = forrelCov n ε i j :=
    covariance_eval_multivariateGaussian h i j
  rw [covariance_eq_sub (hLp i) (hLp j), hMean i, zero_mul, sub_zero] at hc
  exact hc

/-- Positive semidefiniteness allows the score mean to be computed from the covariance. -/
private theorem score_mean_if_psd {ε : ℝ} (h : (forrelCov n ε).PosSemidef) :
    (∫ z : EuclideanSpace ℝ (PIdx n), score z ∂(gaussianForrelation n ε)) = ε := by
  let G := gaussianForrelation n ε
  let _ : IsGaussian G := by
    change IsGaussian (multivariateGaussian (0 : EuclideanSpace ℝ (PIdx n)) (forrelCov n ε))
    infer_instance
  let L (k : PIdx n) : EuclideanSpace ℝ (PIdx n) →L[ℝ] ℝ :=
    EuclideanSpace.proj k
  have hLp (k : PIdx n) : MemLp (fun z : EuclideanSpace ℝ (PIdx n) => z k) 2 G :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp (L k)
  have hInt (i j : Idx n) : Integrable
      (fun z : EuclideanSpace ℝ (PIdx n) => hadEntry i j * (z (.inl i) * z (.inr j))) G :=
    ((hLp (.inl i)).integrable_mul (hLp (.inr j))).const_mul _
  have hScore (z : EuclideanSpace ℝ (PIdx n)) : score z =
      (N n : ℝ)⁻¹ * ∑ i, ∑ j, hadEntry i j * (z (.inl i) * z (.inr j)) := by
    unfold score
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hInner (i : Idx n) :
      (∫ z, ∑ j, hadEntry i j * (z (.inl i) * z (.inr j)) ∂G) =
        ∑ j, hadEntry i j * (ε * hadEntry i j) := by
    rw [integral_finsetSum _ (fun j _ => hInt i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    change hadEntry i j *
      (∫ z, z (.inl i) * z (.inr j) ∂gaussianForrelation n ε) = _
    rw [entry_second h]
    rfl
  change (∫ z, score z ∂G) = ε
  simp_rw [hScore]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hInt i j))]
  simp_rw [hInner]
  have hN : (N n : ℝ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0))
  have eqTerm (i j : Idx n) : hadEntry i j * (ε * hadEntry i j) = ε * (N n : ℝ)⁻¹ := by
    rw [show hadEntry i j * (ε * hadEntry i j) = ε * hadEntry i j ^ 2 by ring, had_entry_sq]
  simp_rw [eqTerm, Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul]
  field_simp

/-- Claim 6.2 for the actual source Gaussian at any nonnegative covariance scale. -/
theorem score_mean {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ z : EuclideanSpace ℝ (PIdx n), score z ∂(gaussianForrelation n ε)) = ε :=
  score_mean_if_psd (model_covariance_psd hε)

/-- At unit scale, singleton cross-moments in Claim 4.1 are the Walsh entries. -/
theorem singleton_moment (i j : Idx n) :
    gaussMoment n {i} {j} = hadEntry i j := by
  simpa [gaussMoment, forrelCov] using
    entry_second (model_covariance_psd (n := n) (ε := 1) zero_le_one)
      (Sum.inl i) (Sum.inr j)

/-- The numerical choice of covariance scale in the fixed paper is nonnegative. -/
theorem eps_nonnegative (n : ℕ) : 0 ≤ eps n := by
  have hN : (1 : ℝ) ≤ (N n : ℝ) := by
    unfold N
    exact_mod_cast Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) n)
  unfold eps
  exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (Real.log_nonneg hN))

/-- Claim 6.2 at the exact covariance scale of Section 4.2. -/
theorem fixed_score_mean (n : ℕ) :
    (∫ z : EuclideanSpace ℝ (PIdx n), score z ∂(gaussianForrelation n (eps n))) = eps n :=
  score_mean (eps_nonnegative n)

/-- The real matrix of the normalized Walsh kernel in the source covariance and score. -/
noncomputable def sourceWalsh (n : ℕ) : Matrix (Idx n) (Idx n) ℝ :=
  fun i j => hadEntry i j

/-- The source matrix has orthonormal real columns. -/
theorem source_walsh_gram (n : ℕ) : (sourceWalsh n)ᵀ * sourceWalsh n = 1 := by
  ext i j
  simpa only [sourceWalsh, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    (had_entry_columns i j)

end Qatlib.Papers.BQPvsPHRaz18.OracleSep
