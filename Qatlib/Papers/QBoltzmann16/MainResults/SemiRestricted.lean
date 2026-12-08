/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QBoltzmann16.MainResults.SingleQubitMagnetization
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Clamped semi-restricted quantum Boltzmann machines

For a fixed visible assignment, Eq. (35) of arXiv:1601.02036v1 has no hidden-hidden
interactions. We construct its full finite tensor operator and prove Gibbs factorization,
the one-site expectation of Eq. (36), and the pointwise classical limit of Eq. (37).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Qatlib.Papers.QBoltzmann16.MainResults
open Qatlib.Concepts.GateVocabulary.GateVocab
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator Topology

namespace Qatlib.Papers.QBoltzmann16.MainResults.SemiRestricted

noncomputable section

private def leftTensor {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Matrix I I ℂ →ₐ[ℂ] Matrix (I × J) (I × J) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix J J ℂ)
  map_zero' := Matrix.zero_kronecker _
  map_one' := Matrix.one_kronecker_one
  map_add' A B := Matrix.add_kronecker A B _
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]

private def rightTensor {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Matrix J J ℂ →ₐ[ℂ] Matrix (I × J) (I × J) ℂ where
  toFun B := (1 : Matrix I I ℂ) ⊗ₖ B
  map_zero' := Matrix.kronecker_zero _
  map_one' := Matrix.one_kronecker_one
  map_add' A B := Matrix.kronecker_add _ A B
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- The exponential of a sum of operators on separate registers is the tensor of exponentials. -/
theorem exp_tensor_add {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  have h : Commute (A ⊗ₖ (1 : Matrix J J ℂ)) ((1 : Matrix I I ℂ) ⊗ₖ B) := by
    simp only [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hL := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (leftTensor (I := I) (J := J))
    (leftTensor (I := I) (J := J)).toLinearMap.continuous_of_finiteDimensional A
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix I I ℂ)).symm ▸ edist_lt_top _ _)
  have hR := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (rightTensor (I := I) (J := J))
    (rightTensor (I := I) (J := J)).toLinearMap.continuous_of_finiteDimensional B
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix J J ℂ)).symm ▸ edist_lt_top _ _)
  change NormedSpace.exp A ⊗ₖ (1 : Matrix J J ℂ) = NormedSpace.exp (A ⊗ₖ (1 : Matrix J J ℂ)) at hL
  change (1 : Matrix I I ℂ) ⊗ₖ NormedSpace.exp B = NormedSpace.exp ((1 : Matrix I I ℂ) ⊗ₖ B) at hR
  rw [Matrix.exp_add_of_commute _ _ h, ← hL, ← hR, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Computational basis of the ordered hidden-qubit register. -/
def Hidden : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 2 × Hidden n

instance instFintypeHidden (n : ℕ) : Fintype (Hidden n) :=
  Nat.rec (motive := fun k => Fintype (Hidden k)) (inferInstance : Fintype Unit)
    (fun k ih => letI : Fintype (Hidden k) := ih; inferInstanceAs (Fintype (Fin 2 × Hidden k))) n

instance instDecidableEqHidden (n : ℕ) : DecidableEq (Hidden n) :=
  Nat.rec (motive := fun k => DecidableEq (Hidden k)) (inferInstance : DecidableEq Unit)
    (fun k ih => letI : DecidableEq (Hidden k) := ih; inferInstanceAs (DecidableEq (Fin 2 × Hidden k))) n

/-- Effective longitudinal hidden field for the fixed visible spin assignment in Eq. (35). -/
def effectiveBias {m n : ℕ} (b : Fin n → ℝ) (w : Fin n → Fin m → ℝ)
    (v : Fin m → Bool) (i : Fin n) : ℝ :=
  b i + ∑ j, w i j * (if v j then 1 else -1)

/-- The negative clamped Hamiltonian of Eq. (35), with each term acting only at its site. -/
def hiddenField : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Hidden n) (Hidden n) ℂ
  | 0, _, _ => 0
  | n + 1, gamma, bias =>
      singleQubitFieldMatrix (gamma 0) (bias 0) ⊗ₖ (1 : Matrix (Hidden n) (Hidden n) ℂ) +
        (1 : Operator 2) ⊗ₖ hiddenField n (gamma ∘ Fin.succ) (bias ∘ Fin.succ)

/-- The tensor product of the unnormalized one-qubit Gibbs factors. -/
def gibbsFactors : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Hidden n) (Hidden n) ℂ
  | 0, _, _ => 1
  | n + 1, gamma, bias =>
      NormedSpace.exp (singleQubitFieldMatrix (gamma 0) (bias 0)) ⊗ₖ
        gibbsFactors n (gamma ∘ Fin.succ) (bias ∘ Fin.succ)

/-- Eq. (35) exponentiates to a tensor product for any number of hidden qubits. -/
theorem exp_hiddenField (n : ℕ) (gamma bias : Fin n → ℝ) :
    NormedSpace.exp (hiddenField n gamma bias) = gibbsFactors n gamma bias := by
  induction n with
  | zero => rw [hiddenField, gibbsFactors, NormedSpace.exp_zero]
  | succ n ih => rw [hiddenField, gibbsFactors, exp_tensor_add, ih]

/-- Pauli `Z` acting at a specified hidden site, with identity on the other sites. -/
def hiddenZ : (n : ℕ) → Fin n → Matrix (Hidden n) (Hidden n) ℂ
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (pauliFin 3 ⊗ₖ (1 : Matrix (Hidden n) (Hidden n) ℂ))
      (fun j => (1 : Operator 2) ⊗ₖ hiddenZ n j) i

/-- The scalar closed form for the clamped magnetization of one hidden spin. -/
def siteMagnetization (gamma bias : ℝ) : ℝ :=
  let d := Real.sqrt (gamma ^ 2 + bias ^ 2)
  if d = 0 then 0 else bias / d * Real.tanh d

private theorem trace_local (gamma bias : ℝ) :
    trace (NormedSpace.exp (singleQubitFieldMatrix gamma bias)) =
      ((2 * Real.cosh (Real.sqrt (gamma ^ 2 + bias ^ 2)) : ℝ) : ℂ) := by
  by_cases hn : 0 < gamma ^ 2 + bias ^ 2
  · rw [exp_of_sq_eq_smul_one _ hn (singleQubitFieldMatrix_mul_self gamma bias)]
    have htr : trace (1 : Operator 2) = 2 := by norm_num [Matrix.trace_one]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr, singleQubitFieldMatrix_trace]
    simp [mul_comm, smul_eq_mul]
  · have hh : gamma ^ 2 + bias ^ 2 = 0 := le_antisymm (le_of_not_gt hn) (by positivity)
    have hg : gamma = 0 := by nlinarith [sq_nonneg bias]
    have hb : bias = 0 := by nlinarith [sq_nonneg gamma]
    have hz : singleQubitFieldMatrix gamma bias = 0 := by
      rw [← singleQubitFieldMatrix_eq, hg, hb]
      simp
    rw [hz, NormedSpace.exp_zero, hh]
    norm_num [Matrix.trace_one]

/-- The exact partition function is a product of positive one-site factors. -/
theorem trace_gibbsFactors (n : ℕ) (gamma bias : Fin n → ℝ) :
    trace (gibbsFactors n gamma bias) =
      ((∏ i, 2 * Real.cosh (Real.sqrt (gamma i ^ 2 + bias i ^ 2)) : ℝ) : ℂ) := by
  induction n with
  | zero => simp [gibbsFactors, Matrix.trace_one, Hidden]
  | succ n ih =>
    rw [gibbsFactors, Matrix.trace_kronecker, trace_local, ih, Fin.prod_univ_succ]
    simp only [Complex.ofReal_mul, Function.comp_apply]

private theorem local_numerator (gamma bias : ℝ) :
    (trace (NormedSpace.exp (singleQubitFieldMatrix gamma bias) * pauliFin 3)).re =
      (trace (NormedSpace.exp (singleQubitFieldMatrix gamma bias))).re * siteMagnetization gamma bias := by
  have hp : 0 < (trace (NormedSpace.exp (singleQubitFieldMatrix gamma bias))).re := by
    rw [trace_local, Complex.ofReal_re]
    exact mul_pos (by norm_num) (Real.cosh_pos _)
  have h := singleQubit_z_magnetization gamma bias
  rw [singleQubitFieldMatrix_eq] at h
  simp only [boltzmannAverage, gibbsPartition, neg_neg] at h
  exact ((div_eq_iff hp.ne').mp h).trans (mul_comm _ _)

private theorem site_numerator (n : ℕ) (gamma bias : Fin n → ℝ) (i : Fin n) :
    (trace (gibbsFactors n gamma bias * hiddenZ n i)).re =
      (trace (gibbsFactors n gamma bias)).re * siteMagnetization (gamma i) (bias i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hiddenZ, Fin.cases_zero, gibbsFactors, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.trace_kronecker, Matrix.trace_kronecker, trace_gibbsFactors]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [local_numerator]
      ring
    · rw [hiddenZ, Fin.cases_succ, gibbsFactors, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.trace_kronecker, Matrix.trace_kronecker, trace_local]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [ih]
      exact (mul_assoc _ _ _).symm

/-- Every hidden-site Gibbs expectation in the finite, clamped register has the value in Eq. (36). -/
theorem hidden_z_magnetization (n : ℕ) (gamma bias : Fin n → ℝ) (i : Fin n) :
    (trace (NormedSpace.exp (hiddenField n gamma bias) * hiddenZ n i)).re /
      (trace (NormedSpace.exp (hiddenField n gamma bias))).re =
      siteMagnetization (gamma i) (bias i) := by
  rw [exp_hiddenField, site_numerator]
  have hp : 0 < (trace (gibbsFactors n gamma bias)).re := by
    rw [trace_gibbsFactors, Complex.ofReal_re]
    exact Finset.prod_pos (fun j _ => mul_pos (by norm_num) (Real.cosh_pos _))
  exact (div_eq_iff hp.ne').2 (mul_comm _ _)

/-- Fix the visible spins and insert the effective field from the visible-hidden couplings. -/
theorem clamped_z_magnetization {m n : ℕ} (gamma b : Fin n → ℝ)
    (w : Fin n → Fin m → ℝ) (v : Fin m → Bool) (i : Fin n) :
    (trace (NormedSpace.exp (hiddenField n gamma (effectiveBias b w v)) * hiddenZ n i)).re /
      (trace (NormedSpace.exp (hiddenField n gamma (effectiveBias b w v)))).re =
      siteMagnetization (gamma i) (effectiveBias b w v i) :=
  hidden_z_magnetization n gamma (effectiveBias b w v) i

/-- The one-site magnetization tends to the classical clamped value as the transverse field vanishes. -/
theorem magnetization_classical_limit (bias : ℝ) :
    Filter.Tendsto (fun gamma => siteMagnetization gamma bias) (𝓝 0) (𝓝 (Real.tanh bias)) := by
  by_cases hb : bias = 0
  · subst bias
    simp [siteMagnetization]
  · let d (x : ℝ) := Real.sqrt (x ^ 2 + bias ^ 2)
    have hd : ∀ x, d x ≠ 0 := by
      intro x
      exact (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hb))).ne'
    have hc : Continuous d := Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
    have hfun : Continuous (fun x => siteMagnetization x bias) := by
      rw [show (fun x => siteMagnetization x bias) = (fun x => bias / d x * Real.tanh (d x)) by
        funext x
        exact ite_eq_right (hd x)]
      have ht : Continuous Real.tanh := by
        rw [show Real.tanh = (fun x => Real.sinh x / Real.cosh x) from
          funext Real.tanh_eq_sinh_div_cosh]
        exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
      exact (continuous_const.div hc hd).mul (ht.comp hc)
    have hzero : siteMagnetization 0 bias = Real.tanh bias := by
      simp only [siteMagnetization, show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq_eq_abs]
      rcases lt_or_gt_of_ne hb with h | h
      · rw [abs_of_neg h, ite_eq_right (neg_ne_zero.mpr hb), Real.tanh_neg]
        field_simp
      · rw [abs_of_pos h, ite_eq_right hb, div_self hb, one_mul]
    rw [← hzero]
    exact hfun.continuousAt (x := (0 : ℝ))

end

end Qatlib.Papers.QBoltzmann16.MainResults.SemiRestricted
