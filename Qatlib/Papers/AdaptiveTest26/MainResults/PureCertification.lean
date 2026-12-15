/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdaptiveTest26.MainResults.SourceModel
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Certification against a known pure state

For the rank-one case of [SeyfriedSenTomamichel2026], Theorem 1.1 and Lemma 4.2, we
measure the projection onto the reference vector and its complement on each copy.
The accepting outcome has probability equal to the square of the root fidelity.
The resulting fixed schedule uses only copies of the unknown state. For the rank-one
case of Lemma 4.3, an orthogonal contamination of a basis reference gives a matching
inverse-gap lower bound for fixed-length adaptive schedules.

[On the Power of Adaptivity in Testing Quantum States in Fidelity](https://arxiv.org/abs/2609.08733v1)
-/

namespace Qatlib.Papers.AdaptiveTest26.MainResults

open Qatlib.Foundations.PureStateMath Qatlib.Papers.AdaptiveTest26.MainResults
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection
open Matrix
open scoped ComplexOrder MatrixOrder

set_option autoImplicit false

variable {D : ℕ}

/-- The outer product is the matrix product of a column vector and its adjoint row. -/
private theorem outerProduct_eq_vecMulVec (ψ : QState (Fin D)) :
    outerProduct ψ = Matrix.vecMulVec ψ (star ψ) := by
  ext i j
  rw [outerProduct_apply, Matrix.vecMulVec_apply]
  rfl

/-- A normalized vector defines an idempotent outer product. -/
private theorem pure_projector_idempotent {ψ : QState (Fin D)} (hψ : Normalized ψ) :
    outerProduct ψ * outerProduct ψ = outerProduct ψ := by
  have htrace := (isDensityOperator_outerProduct hψ).2
  rw [outerProduct_eq_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at htrace
  rw [outerProduct_eq_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, htrace, one_smul]

/-- Compressing a matrix on both sides by the pure reference projection gives a scalar
multiple of that projection. Its trace gives the scalar. -/
private theorem pure_compression {ψ : QState (Fin D)} (hψ : Normalized ψ) (A : Operator D) :
    outerProduct ψ * A * outerProduct ψ =
      (outerProduct ψ * A * outerProduct ψ).trace • outerProduct ψ := by
  have h :
      outerProduct ψ * A * outerProduct ψ = ((star ψ ᵥ* A) ⬝ᵥ ψ) • outerProduct ψ := by
    rw [outerProduct_eq_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Matrix.trace_smul, (isDensityOperator_outerProduct hψ).2, smul_eq_mul, mul_one]

/-- The reference projection is outcome zero, and its complement is outcome one. -/
@[expose] public noncomputable def pureReferenceEffects (ψ : QState (Fin D)) : PovmEffects D 2 :=
  fun i => if i = 0 then outerProduct ψ else 1 - outerProduct ψ

/-- The two reference effects form a POVM for every normalized reference vector. -/
public theorem isPovmEffects_pureReferenceEffects
    {ψ : QState (Fin D)} (hψ : Normalized ψ) : IsPovmEffects (pureReferenceEffects ψ) := by
  have hP := outerProduct_posSemidef ψ
  have hcomp : (1 - outerProduct ψ).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - outerProduct ψ)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.isHermitian.eq,
      sub_mul, one_mul, mul_sub, mul_one, pure_projector_idempotent hψ, sub_self, sub_zero] at h
    exact h
  constructor
  · intro i
    fin_cases i
    · simpa [pureReferenceEffects] using hP
    · simpa [pureReferenceEffects] using hcomp
  · simp [Fin.sum_univ_two, pureReferenceEffects]

/-- For a normalized pure reference and any density operator, the probability of passing
the projection measurement equals the square of the trace-norm root fidelity. -/
public theorem pure_reference_outcome_eq_rootFidelity_sq
    {ψ : QState (Fin D)} (hψ : Normalized ψ) {ρ : Operator D} (hρ : IsDensityOperator ρ) :
    outcomeProb (pureReferenceEffects ψ) ρ 0 = RootFidelity ρ (outerProduct ψ) ^ 2 := by
  let P := outerProduct ψ
  have hP : IsDensityOperator P := isDensityOperator_outerProduct hψ
  have hPP : P * P = P := pure_projector_idempotent hψ
  have hsqrt {A : Operator D} (hA : A.PosSemidef) :
      CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_real_sqrt _ hA.nonneg, cfcₙ_eq_cfc]
  have hP_sqrt : cfc Real.sqrt P = P := by
    rw [← hsqrt hP.1]
    exact CFC.sqrt_unique hPP hP.1.nonneg
  have hp_psd : (P * ρ * P).PosSemidef := by
    simpa only [hP.1.isHermitian.eq] using hρ.1.conjTranspose_mul_mul_same P
  let p := (P * ρ * P).trace.re
  have hp : 0 ≤ p := (Complex.nonneg_iff.mp hp_psd.trace_nonneg).1
  have hp_cast : ((p : ℝ) : ℂ) = (P * ρ * P).trace := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hp_psd.trace_nonneg).2
  have hcompress : P * ρ * P = p • P := by
    change P * ρ * P = ((p : ℝ) : ℂ) • P
    rw [hp_cast]
    exact pure_compression hψ ρ
  have hroot : cfc Real.sqrt (P * ρ * P) = Real.sqrt p • P := by
    rw [← hsqrt hp_psd]
    refine CFC.sqrt_unique ?_ (hP.1.smul (Real.sqrt_nonneg p)).nonneg
    rw [smul_mul_assoc, mul_smul_comm, hPP, smul_smul, Real.mul_self_sqrt hp, ← hcompress]
  have hρroot : (CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hgram :
      (cfc Real.sqrt ρ * P)ᴴ * (cfc Real.sqrt ρ * P) = P * ρ * P := by
    rw [← hsqrt hρ.1, Matrix.conjTranspose_mul, hP.1.isHermitian.eq,
      hρroot.isHermitian.eq, ← Matrix.mul_assoc, Matrix.mul_assoc P,
      CFC.sqrt_mul_sqrt_self _ hρ.1.nonneg]
  have htrace : (P * ρ * P).trace = (P * ρ).trace := by
    rw [Matrix.trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc, hPP]
  change (P * ρ).trace.re = RootFidelity ρ P ^ 2
  rw [RootFidelity, hP_sqrt, SchattenOne, hgram, hroot, Matrix.trace_smul, hP.2]
  simpa [p, htrace, Complex.real_smul] using (Real.sq_sqrt hp).symm

/-- Measure the reference projection on each fresh copy and accept when every outcome is
zero. The one-component mixture represents a deterministic measurement schedule. -/
@[expose] public noncomputable def pureReferenceCertifier (ψ : QState (Fin D)) (N : ℕ) :
    RandomizedNonAdaptiveStrategy D 2 where
  support := 1
  weight := fun _ => 1
  component := fun _ => {
    steps := N
    stream := fun _ => .rho
    povm := fun _ => pureReferenceEffects ψ
    decide := fun h => decide (h = fun _ => 0)
  }
  weight_nonneg := fun _ => zero_le_one
  weight_sum := by simp

/-- The fixed schedule accepts exactly when the reference projection passes on every
copy, with probability equal to the corresponding power of the squared root fidelity. -/
public theorem pure_reference_certifier_acceptance
    {ψ : QState (Fin D)} (hψ : Normalized ψ) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (N : ℕ) :
    randomizedAcceptProb (pureReferenceCertifier ψ N) ρ (outerProduct ψ) =
      (RootFidelity ρ (outerProduct ψ) ^ 2) ^ N := by
  classical
  simp only [randomizedAcceptProb, pureReferenceCertifier, one_mul,
    nonAdaptiveAcceptProb, decide_eq_true_eq, stateFor]
  change (∑ _ : Fin 1, ∑ h : OutcomeRecord 2 N,
    (if h = (fun _ => 0) then (1 : ℝ) else 0) *
      ∏ t : Fin N, outcomeProb (pureReferenceEffects ψ) ρ (h t)) = _
  rw [Fin.sum_univ_one]
  rw [Finset.sum_eq_single (fun _ : Fin N => (0 : Fin 2))]
  · simp [pure_reference_outcome_eq_rootFidelity_sq hψ hρ]
  · intro h _ hh
    simp [hh]
  · simp

/-- For every dimension, every normalized pure reference, and every gap in `(0,1)`,
a nonadaptive single-copy certifier achieves the paper's success floor with at most
`C / ε` copies of the unknown state. The constant is uniform in the reference and gap. -/
public theorem exists_pure_reference_certifier :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (ψ : QState (Fin D)), Normalized ψ →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ S : RandomizedNonAdaptiveStrategy D 2,
          IsCorrectNonAdaptiveCertifier S (outerProduct ψ) ε ∧
          (S.worstTotalCopies : ℝ) ≤ C / ε := by
  refine ⟨Real.log 100 + 1, by positivity, ?_⟩
  intro d ψ hψ ε hε hε₁
  let N := ⌈Real.log 100 / ε⌉₊
  have hN : Real.log 100 ≤ (N : ℝ) * ε :=
    (div_le_iff₀ hε).mp (Nat.le_ceil _)
  refine ⟨pureReferenceCertifier ψ N, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ _
    exact isPovmEffects_pureReferenceEffects hψ
  · intros
    rfl
  · rw [pure_reference_certifier_acceptance hψ (isDensityOperator_outerProduct hψ),
      rootFidelity_self (isDensityOperator_outerProduct hψ)]
    norm_num [SuccessFloor]
  · intro ρ hρ halt
    have hF : 0 ≤ RootFidelity ρ (outerProduct ψ) := rootFidelity_nonneg _ _
    have hgap : RootFidelity ρ (outerProduct ψ) ≤ 1 - ε := halt
    have hsq : RootFidelity ρ (outerProduct ψ) ^ 2 ≤ 1 - ε := by
      calc
        _ ≤ (1 - ε) ^ 2 := by gcongr
        _ ≤ 1 - ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁.le)]
    rw [pure_reference_certifier_acceptance hψ hρ]
    calc
      _ ≤ Real.exp (-ε) ^ N :=
        pow_le_pow_left₀ (sq_nonneg _) (hsq.trans (Real.one_sub_le_exp_neg ε)) _
      _ = Real.exp (-(↑N * ε)) := by rw [← Real.exp_nat_mul, mul_neg]
      _ ≤ Real.exp (-(Real.log 100)) := Real.exp_le_exp.mpr (neg_le_neg hN)
      _ = 1 - SuccessFloor := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num [SuccessFloor]
  · have hcopies : (pureReferenceCertifier ψ N).worstTotalCopies = N := by
      apply Nat.le_antisymm
      · exact Finset.sup_le fun _ _ => le_rfl
      · let first : Fin (pureReferenceCertifier ψ N).support := ⟨0, Nat.zero_lt_one⟩
        exact Finset.le_sup (f := fun i => ((pureReferenceCertifier ψ N).component i).steps)
          (Finset.mem_univ first)
    rw [hcopies]
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log 100 / ε)).le.trans ?_
    apply (le_div_iff₀ hε).mpr
    rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    linarith

/-- The basis vector at `i` has unit norm. -/
private theorem normalized_basis_vector (i : Fin D) :
    Normalized (fun j : Fin D => if j = i then (1 : ℂ) else 0) := by
  classical
  simp [Normalized, apply_ite]

/-- The outer product of a basis vector is the corresponding basis projection. -/
private theorem outerProduct_basis_vector (i : Fin D) :
    outerProduct (fun j : Fin D => if j = i then (1 : ℂ) else 0) = basisProj D i := by
  ext a b
  rw [outerProduct_apply]
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst a; subst b; simp [basisProj]
  · subst a; simp [basisProj, hb, Ne.symm hb]
  · subst b; simp [basisProj, ha]
  · simp [basisProj, ha, hb, Matrix.diagonal_apply]

/-- An adaptive single-copy certifier for a basis reference needs at least
`49 / (100 * ε)` copies when the dimension contains a second basis vector and
`0 < ε ≤ 1/2`. At every history the contaminated state retains at least a
`1 - 2 * ε` fraction of the reference's outcome probabilities. -/
public theorem adaptive_certifier_basis_reference_copy_lower_bound {O : ℕ}
    {i j : Fin D} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 2)
    (S : AdaptiveStrategy D O) (hS : IsCorrectAdaptiveCertifier S (basisProj D i) ε) :
    (49 / (100 * ε) : ℝ) ≤ S.steps := by
  let σ := basisProj D i
  let τ := basisProj D j
  let a : ℝ := 1 - 2 * ε
  let b : ℝ := 2 * ε
  let ρ := a • σ + b • τ
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hσ : IsDensityOperator σ := isDensityOperator_basisProj i
  have hτ : IsDensityOperator τ := isDensityOperator_basisProj j
  have hρ : IsDensityOperator ρ := by
    refine ⟨(hσ.1.smul ha).add (hτ.1.smul hb), ?_⟩
    change (a • σ + b • τ).trace = 1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hσ.2, hτ.2]
    have hab : a + b = 1 := by dsimp [a, b]; ring
    rw [Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add, hab]
    norm_num
  have hpass : (σ * ρ).trace.re = a := by
    have htrace : (basisProj D i).trace = 1 := hσ.2
    change (σ * (a • σ + b • τ)).trace.re = a
    rw [mul_add, mul_smul_comm, mul_smul_comm,
      basisProj_mul_self i, basisProj_mul_basisProj_eq_zero hij]
    simp [htrace, Matrix.trace_smul, Complex.real_smul]
  have hF : RootFidelity ρ σ ^ 2 = a := by
    let ψ : QState (Fin D) := fun k => if k = i then 1 else 0
    have h := pure_reference_outcome_eq_rootFidelity_sq (normalized_basis_vector i) hρ
    change (outerProduct ψ * ρ).trace.re = RootFidelity ρ (outerProduct ψ) ^ 2 at h
    rw [outerProduct_basis_vector i] at h
    exact h.symm.trans hpass
  have halt : IsH1 ε ρ σ := by
    change RootFidelity ρ σ ≤ 1 - ε
    have hR := rootFidelity_nonneg ρ σ
    have hgap : a ≤ (1 - ε) ^ 2 := by dsimp [a]; nlinarith [sq_nonneg ε]
    by_contra! h
    have hsq : (1 - ε) ^ 2 < RootFidelity ρ σ ^ 2 := by
      gcongr
      linarith
    linarith
  have hweight (E : PovmEffects D O) (hE : IsPovmEffects E) (o : Fin O) :
      a * outcomeProb E σ o ≤ outcomeProb E ρ o := by
    have heq : outcomeProb E ρ o = a * outcomeProb E σ o + b * outcomeProb E τ o := by
      simp only [outcomeProb, ρ, mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [heq]
    exact le_add_of_nonneg_right (mul_nonneg hb (outcomeProb_nonneg hE.1 hτ.1 o))
  obtain ⟨hadmissible, hstream, hnull, hsound⟩ := hS
  have hprod : (∏ _ : Fin S.steps, a) = a ^ S.steps := by simp
  have hcompare : a ^ S.steps * adaptiveAcceptProb S σ σ ≤ adaptiveAcceptProb S ρ σ := by
    simp only [adaptiveAcceptProb, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
    simp only [hstream, stateFor]
    rw [← hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun t _ => mul_nonneg ha (outcomeProb_nonneg (hadmissible t _).1 hσ.1 _))
      (fun t _ => hweight _ (hadmissible t _) _)
  have hbern : 1 - (S.steps : ℝ) * (2 * ε) ≤ a ^ S.steps := by
    simpa [a, sub_eq_add_neg, mul_neg] using
      (one_add_mul_le_pow (a := -(2 * ε)) (by linarith : -2 ≤ -(2 * ε)) S.steps)
  have hbound := (mul_le_mul_of_nonneg_left hnull (pow_nonneg ha S.steps)).trans
    (hcompare.trans (hsound ρ hρ halt))
  have hlinear := (mul_le_mul_of_nonneg_right hbern successFloor_pos.le).trans hbound
  change (1 - (S.steps : ℝ) * (2 * ε)) * (99 / 100) ≤ 1 - 99 / 100 at hlinear
  apply (div_le_iff₀ (by positivity : 0 < 100 * ε)).mpr
  nlinarith

end Qatlib.Papers.AdaptiveTest26.MainResults
