/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.ThermalSourcePrefixes
public import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
public import Mathlib.Tactic.FinCases

@[expose] public section

open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! A selection from the original strict consumer whose scope corresponds exactly to the four modules covered here.
The original source bank, LCU/OAA/controller material, and its old gatekeeping are not imported or carried over to the current combination. -/
set_option autoImplicit false
namespace QatlibTests.ThermalSourceIntakeRegression
noncomputable section
open Matrix Qatlib.Papers.ThermalDrift26.ThermalSampling
open Qatlib.Concepts.ChannelTheory.Stinespring (pauliZ)
open scoped BigOperators ComplexOrder
-- Literal original exponential CP branch at the physical positive sign.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L))
    (tau : ℝ) (j : Fin L) (rho : Qatlib.Foundations.PureStateMath.Operator d) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument F p (Real.tanh (tau / 2))).branch (j, true) rho =
      ((p.prob j / (2 * Real.cosh tau) : ℝ) : ℂ) •
        (NormedSpace.exp (((-tau / 2 : ℝ) : ℂ) • F.sigma j) * rho *
          NormedSpace.exp (((-tau / 2 : ℝ) : ℂ) • F.sigma j)) :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_thermal F p tau j true rho

-- Opposite sign, including negative tau; no hidden positivity assumption.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L))
    (tau : ℝ) (j : Fin L) (rho : Qatlib.Foundations.PureStateMath.Operator d) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument F p (Real.tanh (tau / 2))).branch (j, false) rho =
      ((p.prob j / (2 * Real.cosh tau) : ℝ) : ℂ) •
        (NormedSpace.exp (((tau / 2 : ℝ) : ℂ) • F.sigma j) * rho *
          NormedSpace.exp (((tau / 2 : ℝ) : ℂ) • F.sigma j)) :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_thermal F p tau j false rho

example (L n : ℕ) (negative : Fin L → Bool) (word : Fin L → Fin n → Fin 4)
    (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ) (rho : Qatlib.Foundations.PureStateMath.DensityOperator (2 ^ n)) (j : Fin L) :
    ∑ b : Bool, (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw (Qatlib.Papers.ThermalDrift26.ThermalSampling.signedPauliFamily L n negative word) p
      (Real.tanh (tau / 2)) rho).prob (j, b) = p.prob j :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_index _ p _ rho j

example {L N d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ)
    (w : Fin N → Fin L × Bool) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d)
    (reference : (Fin N → Fin L × Bool) → Qatlib.Foundations.PureStateMath.DensityOperator d) :
    ((Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw F p (Real.tanh (tau / 2)) N rho).prob w : ℂ) •
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState F p (Real.tanh (tau / 2)) N rho reference w).val =
      ((∏ k : Fin N, p.prob (w k).1 / (2 * Real.cosh tau) : ℝ) : ℂ) •
        (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus (fun o : Fin L × Bool => Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalStep F tau o.1 o.2) N w * rho.val *
          (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus (fun o : Fin L × Bool => Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalStep F tau o.1 o.2) N w)ᴴ) := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_thermal]

-- Literal Kraus completeness type: every sign, every original index, no
-- postulated channel certificate and no nonzero-probability side condition.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (a : ℝ) :
    ∑ o : Fin L × Bool, (Qatlib.Papers.ThermalDrift26.ThermalSampling.sourceKraus F p a o)ᴴ * Qatlib.Papers.ThermalDrift26.ThermalSampling.sourceKraus F p a o = 1 :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.sourceKraus_complete F p a

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (a : ℝ)
    (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) (j : Fin L) :
    ∑ b : Bool, (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p a rho).prob (j, b) = p.prob j :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_index F p a rho j

private def xzFamily : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily 2 2 where
  sigma := fun j => Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix (if j = 0 then 0 else 2)
  hermitian := fun j => Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_conjTranspose (if j = 0 then 0 else 2)
  square := fun j => Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_mul_self (if j = 0 then 0 else 2)

private def halfLaw : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 2) where
  prob := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

private def mixed : Qatlib.Foundations.PureStateMath.DensityOperator 2 :=
  ⟨Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)), by
    constructor
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    · norm_num [Matrix.trace_diagonal, Fin.sum_univ_two]⟩

private def forward : Fin 2 → Fin 2 × Bool := fun k => if k = 0 then (0,true) else (1,true)

private def forwardBlock : Qatlib.Foundations.PureStateMath.Operator 2 :=
  !![(49/2080 : ℂ), -(63/8450 : ℂ); -(63/8450 : ℂ), (81/2080 : ℂ)]

/-- The exact `forward_branch` invariant under the original hypotheses and resource conventions. -/
private theorem forward_branch : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (1/8) 2).branch forward mixed.val =
    forwardBlock := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [forward, forwardBlock, Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, xzFamily, halfLaw, mixed,
      Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two, Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]

example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw xzFamily halfLaw (1/8) 2 mixed).prob forward = 1 / 16 := by
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (1/8) 2) mixed.val forward = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, forward_branch]
  norm_num [forwardBlock, Matrix.trace, Fin.sum_univ_two]

-- A genuinely positive thermal parameter, rather than only the tau=0 law.
-- tanh(log 3)=4/5 is exact; the noncommuting X/Z path is still physical.
/-- The exact `tanh_positive_test` invariant under the original hypotheses and resource conventions. -/
private theorem tanh_positive_test : Real.tanh ((2 * Real.log 3) / 2) = 4 / 5 := by
  have ht : (2 * Real.log 3) / 2 = Real.log 3 := by ring
  rw [ht, Real.tanh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw xzFamily halfLaw (Real.tanh ((2 * Real.log 3) / 2)) 2 mixed).prob forward =
    1 / 16 := by
  rw [tanh_positive_test]
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (4/5) 2) mixed.val forward = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  norm_num [forward, Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, xzFamily, halfLaw, mixed,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two, Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]

private def signedSigma (j : Fin 3) : Qatlib.Foundations.PureStateMath.Operator 2 :=
  if j = 0 then 1 else if j = 1 then -1 else -(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1)

private def signedFamily : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily 3 2 where
  sigma := signedSigma
  hermitian := by
    intro j
    fin_cases j
    · change (1 : Qatlib.Foundations.PureStateMath.Operator 2)ᴴ = 1
      simp
    · change (-(1 : Qatlib.Foundations.PureStateMath.Operator 2))ᴴ = -1
      simp
    · change (-(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1))ᴴ = -(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1)
      rw [Matrix.conjTranspose_neg, Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_conjTranspose]
  square := by
    intro j
    fin_cases j
    · change (1 : Qatlib.Foundations.PureStateMath.Operator 2) * 1 = 1
      simp
    · change (-(1 : Qatlib.Foundations.PureStateMath.Operator 2)) * -1 = 1
      simp
    · change (-(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1)) * -(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1) = 1
      rw [neg_mul_neg, Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_mul_self]

private def zeroLaw : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 3) where
  prob := ![(1/3 : ℝ), 0, 2/3]
  nonneg := fun j => by fin_cases j <;> norm_num
  sum_one := by
    rw [Fin.sum_univ_three]
    change (1/3 : ℝ) + 0 + 2/3 = 1
    norm_num

example (a : ℝ) (rho : Qatlib.Foundations.PureStateMath.DensityOperator 2) (b : Bool) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw signedFamily zeroLaw a rho).prob (1,b) = 0 := by
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument signedFamily zeroLaw a) rho.val (1,b) = 0
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  simp [zeroLaw]

-- Positive-temperature identity coin: probability is not forced to one half.
example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw signedFamily zeroLaw (1/8) mixed).prob (0,true) = 49/390 := by
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  norm_num [Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, signedFamily, signedSigma, zeroLaw, mixed, Matrix.trace,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]

-- These are conditional one-step identities for an arbitrary legal live
-- state, with the actual CP-derived probabilities and original index law.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ)
    (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) (j : Fin L) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p (Real.tanh (tau / 2)) rho).prob (j,true) =
      p.prob j / 2 * (1 - Real.tanh tau * (Matrix.trace (F.sigma j * rho.val)).re) := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_thermal]
  simp only [reduceIte, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, sub_eq_add_neg, neg_mul, one_mul]

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ)
    (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) :
    ∑ o : Fin L × Bool, ((Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p (Real.tanh (tau / 2)) rho).prob o : ℂ) •
      ((Qatlib.Papers.ThermalDrift26.ThermalSampling.logStep F tau o - Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift F p tau rho) * (Qatlib.Papers.ThermalDrift26.ThermalSampling.logStep F tau o - Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift F p tau rho)) =
        ((tau ^ 2 : ℝ) : ℂ) • (1 : Qatlib.Foundations.PureStateMath.Operator d) - Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift F p tau rho * Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift F p tau rho :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_logStep_covariance F p tau rho

private def zeroQubit : Qatlib.Foundations.PureStateMath.DensityOperator 2 :=
  ⟨Matrix.diagonal (fun k : Fin 2 => if k = 0 then (1 : ℂ) else 0), by
    constructor
    · rw [Matrix.posSemidef_diagonal_iff]
      intro k
      split <;> norm_num
    · norm_num [Matrix.trace_diagonal, Fin.sum_univ_two]⟩

-- Nonzero state-dependent bias: on |0><0|, Z has expectation one.
-- This checks the physical sign, the half-temperature parameter and p_Z=1/2.
example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw xzFamily halfLaw (Real.tanh ((2 * Real.log 3) / 2)) zeroQubit).prob (1,true) =
    1 / 164 := by
  rw [tanh_positive_test, Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_weak]
  norm_num [halfLaw, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, zeroQubit, xzFamily, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]

example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw xzFamily halfLaw (Real.tanh ((2 * Real.log 3) / 2)) zeroQubit).prob (1,false) =
    81 / 164 := by
  rw [tanh_positive_test, Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_weak]
  norm_num [halfLaw, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, zeroQubit, xzFamily, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]

example : Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift xzFamily halfLaw (2 * Real.log 3) zeroQubit =
    ((40 * Real.log 3 / 41 : ℝ) : ℂ) • pauliZ := by
  have ht : Real.tanh (2 * Real.log 3) = 40 / 41 := by
    rw [← Qatlib.Papers.ThermalDrift26.ThermalSampling.thermal_sign_bias, tanh_positive_test]
    norm_num
  have he : (∑ j : Fin 2,
      ((halfLaw.prob j * Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation xzFamily zeroQubit j : ℝ) : ℂ) • xzFamily.sigma j) =
      (1 / 2 : ℂ) • pauliZ := by
    norm_num [Fin.sum_univ_two, halfLaw, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, zeroQubit, xzFamily,
      Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two, Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift, ht, he, smul_smul]
  congr 1
  push_cast
  ring

-- Signed identity terms are biased even on I/2; they must not be treated as
-- traceless in the later stopped log process. Zero sampling masses stay zero.
example (tau : ℝ) : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw signedFamily zeroLaw (Real.tanh (tau / 2)) mixed).prob (0,true) =
    (1 - Real.tanh tau) / 6 := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_thermal]
  norm_num [zeroLaw, signedFamily, signedSigma, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, mixed,
    Matrix.trace, Fin.sum_univ_two, Matrix.diagonal_apply]
  ring

example (tau : ℝ) (b : Bool) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw signedFamily zeroLaw (Real.tanh (tau / 2)) zeroQubit).prob (1,b) = 0 := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_thermal]
  norm_num [zeroLaw]

-- Literal full-history disintegration; the state on the right is the
-- normalized branch of the same prefix instrument, with no positive-mass
-- side condition. Thus zero histories remain meaningful.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (a : ℝ)
    (N : ℕ) (w : Fin N → Fin L × Bool) (o : Fin L × Bool) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d)
    (reference : (Fin N → Fin L × Bool) → Qatlib.Foundations.PureStateMath.DensityOperator d) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw F p a (N + 1) rho).prob (Fin.snoc w o) =
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw F p a N rho).prob w *
        (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p a (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState F p a N rho reference w)).prob o :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw_snoc F p a N w o rho reference

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (a : ℝ)
    (N : ℕ) (w : Fin N → Fin L × Bool) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d)
    (reference : (Fin N → Fin L × Bool) → Qatlib.Foundations.PureStateMath.DensityOperator d)
    (G : (Fin L × Bool) → Qatlib.Foundations.PureStateMath.Operator d) :
    let q := Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p a (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState F p a N rho reference w)
    ∑ o : Fin L × Bool, ((Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw F p a (N + 1) rho).prob (Fin.snoc w o) : ℂ) •
      (G o - ∑ v : Fin L × Bool, (q.prob v : ℂ) • G v) = 0 :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw_centered_update F p a N w rho reference G

private def firstX : Fin 1 → Fin 2 × Bool := fun _ => (0,true)

/-- The exact `firstX_mass` invariant under the original hypotheses and resource conventions. -/
private theorem firstX_mass : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw xzFamily halfLaw (4/5) 1 mixed).prob firstX = 1/4 := by
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (4/5) 1) mixed.val firstX = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  norm_num [firstX, Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, xzFamily, halfLaw, mixed, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- The exact `repeatX_mass` invariant under the original hypotheses and resource conventions. -/
private theorem repeatX_mass : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw xzFamily halfLaw (4/5) 2 mixed).prob
    (Fin.snoc firstX (0,true)) = 3281/26896 := by
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (4/5) 2) mixed.val (Fin.snoc firstX (0,true)) = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_snoc, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  norm_num [firstX, Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, xzFamily, halfLaw, mixed, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul]

-- Signs are correlated on the same physical state: this conditional mass
-- differs from 1/4 although the next index marginal still equals p_X=1/2.
example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw xzFamily halfLaw (4/5)
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState xzFamily halfLaw (4/5) 1 mixed (fun _ => mixed) firstX)).prob (0,true) =
      3281/6724 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw_snoc xzFamily halfLaw (4/5) 1 firstX (0,true) mixed (fun _ => mixed)
  rw [firstX_mass, repeatX_mass] at h
  linarith

example (o : Fin 3 × Bool) : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw signedFamily zeroLaw (4/5) 2 mixed).prob
    (Fin.snoc (fun _ : Fin 1 => (1,true)) o) = 0 := by
  have hz : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw signedFamily zeroLaw (4/5) 1 mixed).prob (fun _ => (1,true)) = 0 := by
    change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument signedFamily zeroLaw (4/5) 1) mixed.val (fun _ => (1,true)) = 0
    rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
    simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
    norm_num [zeroLaw]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw_snoc signedFamily zeroLaw (4/5) 1 _ o mixed (fun _ => zeroQubit), hz, zero_mul]


end
end QatlibTests.ThermalSourceIntakeRegression
