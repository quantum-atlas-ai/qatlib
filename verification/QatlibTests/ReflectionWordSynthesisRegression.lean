/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.CountedPhaseSynthesis
import Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.ReflectionWordStability

/-!
# Consumer tests for single-qubit word synthesis

The completed pair has a degree-one primary polynomial and a nonzero
residual. We check its two readouts at an interior signal, realize a real
polynomial strictly inside the amplitude bound, and apply the stability
estimates to different one-step words.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.ReflectionWordSynthesisRegression

open Matrix Polynomial
open Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.CountedPhaseSynthesis
open Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.PhaseConventionTransport
open Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.ReflectionWordStability
open scoped Matrix.Norms.L2Operator

/-- A nonconstant completed pair with a nonzero residual comes from one
quarter-turn phase. The counted compiler reproduces both amplitudes at
the signal `3/5` with one query and at most 28 arithmetic operations. -/
theorem degree_one_counted_compilation :
    let P : Polynomial ℂ := C Complex.I * X
    let Q : Polynomial ℂ := C (-Complex.I)
    let s := lqSynthWithCount 1 P Q
    let Φ := s.1.2.map Complex.arg
    Φ.length = 1 ∧ s.2 ≤ 28 ∧
      s.1.1 * reflectionWord (3 / 5) Φ 0 0 = Complex.I * (3 / 5) ∧
      s.1.1 * reflectionWord (3 / 5) Φ 1 0 = -(Complex.I * (4 / 5)) := by
  dsimp only
  have hi : IsPhase Complex.I := isPhase_iff_normSq.mpr (by simp [Complex.normSq])
  have hc : Th3Pair 1 (C Complex.I * X) (C (-Complex.I)) :=
    th3_pair_iff_response.mpr
      ⟨1, [Complex.I], by simp [IsPhase], by simpa using hi, rfl,
        by simpa only [mul_one] using responseP_singleton 1 Complex.I,
        by simp [Complex.conj_I]⟩
  obtain ⟨_, _, _, hlen, _, _, _, _, hcost, hpoint⟩ := counted_words_of_th3_pair hc
  have hx : (3 / 5 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hs : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  obtain ⟨hP, hQ⟩ := hpoint _ hx
  refine ⟨hlen, by simpa [strippingBudget] using hcost, ?_, ?_⟩
  · norm_num at hP ⊢
    exact hP
  · rw [hs] at hQ
    norm_num at hQ ⊢
    simpa only [mul_comm] using hQ

/-- Two distinct phases give the converted rotation pair with the prescribed
order, common scalar, and residual sign. Both converted phases are unitary. -/
theorem two_phase_convention :
    let zs : List ℂ := [1, Complex.I]
    (rotationPhases zs).length = 2 ∧
      (∀ z ∈ rotationPhases zs, IsPhase z) ∧
      eq3Pair 1 (rotationPhases zs) = (-responseP 1 zs, responseQ 1 zs) := by
  dsimp only
  refine ⟨rotation_phases_length _, rotation_phases_isPhase ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simp [IsPhase]
    · exact isPhase_iff_normSq.mpr (by simp [Complex.normSq])
  · simpa [pow_two, Complex.I_mul_I, map_neg] using eq3_pair_of_response 1 [1, Complex.I]

/-- The polynomial `x/2` has a one-query realization in both word
conventions and yields the nonzero real readout `3/10` at the interior signal. -/
theorem half_signal_two_realizations :
    ∃ Φ : List ℝ, Φ.length = 1 ∧
      (reflectionWord (3 / 5) Φ 0 0).re = 3 / 10 ∧
      (star Complex.I *
        signalWord (3 / 5) 1 (rotationPhases (Φ.map anglePhase)) 0 0).re = 3 / 10 := by
  let p : Polynomial ℝ := C (1 / 2) * X
  have hd : p.degree ≤ (1 : WithBot ℕ) := by simp [p]
  have hp : HasRealParity 1 p := by
    simp [HasRealParity, p, mul_comp, C_comp]
  have hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 := by
    intro x hx
    simp only [p, eval_mul, eval_C, eval_X, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨Φ, hlen, h⟩ := real_polynomial_words p (by decide) hd hp hb
  have hh := h (3 / 5) (by norm_num)
  refine ⟨Φ, hlen, ?_⟩
  norm_num [p] at hh ⊢
  exact hh

/-- The phase perturbation estimates apply to different one-step words,
a nonzero Euclidean input, and a density matrix with nonzero coherence. -/
theorem one_step_stability :
    let A := reflectionWord (3 / 5) [0]
    let B := reflectionWord (3 / 5) [Real.pi / 2]
    let δ := ‖anglePhase 0 - anglePhase (Real.pi / 2)‖
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    0 < δ ∧ ‖A - B‖ ≤ δ ∧
      ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
        ((A - B) *ᵥ (EuclideanSpace.equiv (Fin 2) ℂ) v)‖ ≤ δ * ‖v‖ ∧
      Matrix.traceNorm (A * ρ * Aᴴ - B * ρ * Bᴴ) ≤ 2 * δ * Matrix.traceNorm ρ := by
  dsimp only
  have hx : (3 / 5 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply norm_pos_iff.mpr
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    norm_num [anglePhase] at hre
  · simpa using reflection_word_opNorm_sub_le [0] [Real.pi / 2] rfl _ hx
  · simpa using reflection_word_euclidean_sub_le [0] [Real.pi / 2] rfl _ _ hx
  · simpa using reflection_word_traceNorm_sub_le [0] [Real.pi / 2] rfl _ _ hx

#print axioms degree_one_counted_compilation
#print axioms two_phase_convention
#print axioms half_signal_two_realizations
#print axioms one_step_stability

end QatlibTests.ReflectionWordSynthesisRegression
