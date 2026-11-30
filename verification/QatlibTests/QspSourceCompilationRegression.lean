/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QspSimulation.Achievability.Compilation
public import Mathlib.Tactic.ComputeDegree

@[expose] public section


/-!
# Simulated QSP Regression

Examples consume the fixed-point search compilation directly: the minus-theta target has an exact non-identity Fourier pair, one phase table works on the whole closed interval with a measured success bound, witness kernels check the endpoints and midpoint, and zero-angle normalization holds for every table including the empty one.
-/
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QsvtCore.PhaseExistence

set_option autoImplicit false
noncomputable section

namespace Tests.DevLcSourceCompilationRegression

open Polynomial Matrix

/-- The full statement, written out standalone; it consumes the fixed
construction directly and adds no extra hypotheses. -/
example (N : ℕ) (h : ℝ → ℝ) (A Qt : Polynomial ℝ) (eps : ℝ)
    (hN : Even N) (hp : 0 < N) (hodd : ∀ theta, h (-theta) = -h theta)
    (hAeven : A.comp (-X) = A) (hQtodd : Qt.comp (-X) = -Qt)
    (hAdeg : A.degree ≤ (N : WithBot ℕ)) (hQtdeg : Qt.degree < (N : WithBot ℕ))
    (heps : 0 < eps) (heps16 : eps ≤ 1/16)
    (happrox : ∀ theta ∈ Set.Icc 0 (2 * Real.pi),
      ‖realEval A (Real.cos (theta/2) : ℂ) + Complex.I * (Real.sin (theta/2) : ℂ) *
        realEval Qt (Real.cos (theta/2) : ℂ) - Complex.exp (Complex.I * (h theta : ℂ))‖ ≤ eps) :
    ∃ phis : List ℝ, phis.length = N ∧ ∀ theta ∈ Set.Icc 0 (2 * Real.pi),
      ‖lcPlusAmp phis theta - Complex.exp (Complex.I * (h theta : ℂ))‖ ≤ 8 * eps :=
  lcSourceCompilation N h A Qt eps hN hp hodd hAeven hQtodd hAdeg hQtdeg heps heps16 happrox

private def quadA : Polynomial ℝ := 2 * X^2 - 1
private def quadQt : Polynomial ℝ := -2 * X

/-- An exact Fourier pair for the nonzero odd target `h(theta) = -theta`, a
non-identity target. -/
private theorem quadratic_pair (theta : ℝ) :
    realEval quadA (Real.cos (theta/2) : ℂ) + Complex.I * (Real.sin (theta/2) : ℂ) *
      realEval quadQt (Real.cos (theta/2) : ℂ) = Complex.exp (Complex.I * ((-theta : ℝ) : ℂ)) := by
  have hc := Real.cos_two_mul (theta/2)
  have hs := Real.sin_two_mul (theta/2)
  have he : 2 * (theta/2) = theta := by ring
  rw [he] at hc hs
  rw [show Complex.I * ((-theta : ℝ) : ℂ) = ((-theta : ℝ) : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]
  simp only [realEval, map_eval_ofReal]
  apply Complex.ext <;>
    simp [quadA, quadQt, pow_two, Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    nlinarith [Real.sin_sq_add_cos_sq (theta/2)]

/-- The same phase table works on the whole closed interval, with a nontrivial
measured lower bound on the success probability. -/
private theorem two_phase_consumer : ∃ phis : List ℝ, phis.length = 2 ∧
    sourceSuccessProb phis 0 = 1 ∧
    (∀ theta ∈ Set.Icc 0 (2 * Real.pi),
      ‖lcPlusAmp phis theta - Complex.exp (Complex.I * ((-theta : ℝ) : ℂ))‖ ≤ 1/8 ∧
        49/64 ≤ sourceSuccessProb phis theta ∧ sourceSuccessProb phis theta ≤ 1) := by
  have hpA : quadA.comp (-X) = quadA := by simp [quadA]
  have hpQ : quadQt.comp (-X) = -quadQt := by simp [quadQt]
  have hdA : quadA.degree ≤ (2 : WithBot ℕ) := by unfold quadA; compute_degree
  have hdQ : quadQt.degree < (2 : WithBot ℕ) := by
    unfold quadQt
    compute_degree
    norm_num
  obtain ⟨phis, hlen, _, hz, ha⟩ := exists_qsp_phases_of_even_odd_approximants 2 (fun theta => -theta) quadA quadQt (1/64)
    (by decide) (by norm_num) (by intro theta; simp) hpA hpQ hdA hdQ
    (by norm_num) (by norm_num) (by intro theta _; rw [quadratic_pair]; norm_num)
  refine ⟨phis, hlen, hz, ?_⟩
  intro theta htheta
  convert ha theta htheta using 1 <;> norm_num

/-- The same witness kernel checked at the zero endpoint, the `2 * Real.pi`
endpoint, and through the non-identity response at `Real.pi`. -/
example : ∃ phis : List ℝ, phis.length = 2 ∧ sourceSuccessProb phis 0 = 1 ∧
    49/64 ≤ sourceSuccessProb phis (2 * Real.pi) ∧ lcPlusAmp phis Real.pi ≠ lcPlusAmp phis 0 := by
  obtain ⟨phis, hlen, hz, ha⟩ := two_phase_consumer
  have hpi : Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hend : 2 * Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  refine ⟨phis, hlen, hz, (ha _ hend).2.1, ?_⟩
  intro heq
  have he := (ha _ hpi).1
  rw [heq, lcPlusAmp_zero_angle, mul_comm Complex.I, Complex.exp_ofReal_mul_I] at he
  norm_num at he

/-- Zero-angle normalization holds for any phase table (including the empty
one); the `N > 0` hypothesis of the construction is not widened. -/
example (phis : List ℝ) : sourceSuccessProb phis 0 = 1 := sourceSuccessProb_zero phis

#print axioms Qatlib.Concepts.QspSimulation.Achievability.lcSourceCompilation
#print axioms Qatlib.Concepts.QspSimulation.Achievability.exists_qsp_phases_of_even_odd_approximants
#print axioms Qatlib.Concepts.QspSimulation.Achievability.sourceSuccessProb_eq

end Tests.DevLcSourceCompilationRegression
