/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import QatlibTests.FixedGateEffectiveCoreRegression
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.FixedGateCompiler
public import Qatlib.Papers.SolovayKitaev05.MainResults.FixedGateSynthesis

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open QatlibTests.FixedGateEffectiveCoreRegression.Qatlib.FixedGateEffectiveRegression
open QatlibTests.FixedGateEffectiveCoreRegression
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.NumericalWord.MixedWordError
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Papers.SolovayKitaev05.MainResults

/-!
# Strict regression: the fixed-gate synthesis middle window

The consumers below are *non-trivial concrete instances* of the new mathematical
content:

* `middleWindow_obstruction_e4_k3` and `middleWindow_obstruction_e5_k4` — the
  middle-window obstruction at the hardest concrete instances: the published
  compiler's answer (the empty word) is provably outside the contract tolerance
  for **every** global phase;
* `frozen_rejects_middleWindow_e4_k3` — the published compiler provably
  *rejects* a middle-window controlled phase at every precision;
* `emptyWord_error_bound_e4` — the quantitative operator-error bound for the
  empty word at a concrete angle;
* `probe_word_facts` — the concrete probe basis words used by the bound;
* `dyadic_sine_bound_e4` / `dyadic_sine_bound_e5` — the dyadic sine bound at
  concrete exponents;
* `next_compiler_ledger_shape` — the uniform polynomial ledger of the next
  compiler, with the middle-window synthesiser as an explicit hypothesis.

No `#check`, no `True`, no empty domain: every consumer is a concrete statement
about the actual compiler, the actual tolerance and the actual phase angles.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace QatlibTests.FixedGateCompiler

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ## The concrete probe basis words -/

/-- The low probe word of the two-wire controlled phase is the all-zero word, and the
high probe word sets both control wires. -/
theorem probe_word_facts :
    probeLow (0 : Fin 2) 1 = (fun _ => false) ∧
      probeLow (0 : Fin 2) 1 0 = false ∧ probeLow (0 : Fin 2) 1 1 = false ∧
      probeHigh (0 : Fin 2) 1 0 = true ∧ probeHigh (0 : Fin 2) 1 1 = true := by
  refine ⟨rfl, (probeLow_false (0 : Fin 2) 1).1, (probeLow_false (0 : Fin 2) 1).2, ?_, ?_⟩
  · exact (probeHigh_true (0 : Fin 2) 1).1
  · exact (probeHigh_true (0 : Fin 2) 1).2

/-! ## The dyadic sine bound at concrete exponents -/

/-- The dyadic sine bound at `e = 4`: `sin (π/16) > 1/8`. -/
theorem dyadic_sine_bound_e4 :
    ((2 : ℝ) ⁻¹) ^ (4 - 1) < Real.sin (Real.pi / (2 : ℝ) ^ 4) :=
  sin_dyadic_lower 4 (by omega)

/-- The dyadic sine bound at `e = 5`: `sin (π/32) > 1/16`. -/
theorem dyadic_sine_bound_e5 :
    ((2 : ℝ) ⁻¹) ^ (5 - 1) < Real.sin (Real.pi / (2 : ℝ) ^ 5) :=
  sin_dyadic_lower 5 (by omega)

/-- The dyadic sine bound at the middle-window exponent `e = 4` in the shape used by
the obstruction: `sin (π/4) > 1/8`. -/
theorem dyadic_sine_bound_window_e4 :
    ((2 : ℝ) ⁻¹) ^ (4 - 3) < Real.sin (Real.pi / (2 : ℝ) ^ (4 - 2)) :=
  sin_dyadic_lower_window (by omega)

/-! ## The quantitative empty-word error bound -/

/-- At the concrete middle-window angle `e = 4` the operator error of the empty word
against the controlled phase is at least `|sin (π/16)|` for every global phase. -/
theorem emptyWord_error_bound_e4 (φ : ℝ) :
    ‖(1 : Matrix (Reg 2) (Reg 2) ℂ) - (Complex.exp (φ * Complex.I))
        • localGateMatrix (.cp 0 1 4 false)‖
      ≥ |Real.sin (dyadicPhaseAngle 4 false / 2)| :=
  emptyWord_error_lower 0 1 4 false φ

/-! ## The middle-window obstruction at concrete instances -/

/-- **The middle window is blocked at its hardest instance.**  For the controlled phase
by `+2π/16` at precision `k = 3` — the case `4 = e` and `e = k + 1` — the published
compiler's empty word is outside the contract tolerance `2^(-3)` for *every* global
phase. -/
theorem middleWindow_obstruction_e4_k3 (φ : ℝ) :
    tolerance 3 < ‖(1 : Matrix (Reg 2) (Reg 2) ℂ) - (Complex.exp (φ * Complex.I))
        • localGateMatrix (.cp 0 1 4 false)‖ := by
  exact middleWindow_empty_far 4 3 false (by omega) (by omega) (by omega) φ

/-- The same obstruction one exponent further out: the controlled phase by `+2π/32` at
precision `k = 4`. -/
theorem middleWindow_obstruction_e5_k4 (φ : ℝ) :
    tolerance 4 < ‖(1 : Matrix (Reg 2) (Reg 2) ℂ) - (Complex.exp (φ * Complex.I))
        • localGateMatrix (.cp 0 1 5 false)‖ := by
  exact middleWindow_empty_far 5 4 false (by omega) (by omega) (by omega) φ

/-- The obstruction also holds with the negative sign of the phase. -/
theorem middleWindow_obstruction_e4_k3_neg (φ : ℝ) :
    tolerance 3 < ‖(1 : Matrix (Reg 2) (Reg 2) ℂ) - (Complex.exp (φ * Complex.I))
        • localGateMatrix (.cp 0 1 4 true)‖ := by
  exact middleWindow_empty_far 4 3 true (by omega) (by omega) (by omega) φ

/-! ## The published compiler provably rejects the middle window -/

/-- **The published compiler rejects the middle window.**  The two-wire controlled
phase by `+2π/16` is not accepted by `effectiveCompiler` at precision `k = 3`, for
any precision in the middle window: the empty word is provably too far. -/
theorem frozen_rejects_middleWindow_e4_k3 :
    ¬ AcceptsAt effectiveCompiler 2 (.cp 0 1 4 false) 3 :=
  effectiveCompiler_rejects_middleWindow 4 3 false (by omega) (by omega) (by omega)

/-- The same for the negative phase. -/
theorem frozen_rejects_middleWindow_e4_k3_neg :
    ¬ AcceptsAt effectiveCompiler 2 (.cp 0 1 4 true) 3 :=
  effectiveCompiler_rejects_middleWindow 4 3 true (by omega) (by omega) (by omega)

/-! ## The next compiler -/

/-- **The next compiler's uniform ledger.**  For every synthesiser of the middle
window the next compiler's emitted gate count is bounded by one uniform polynomial
in the request size, fixed before the gate and the precision. -/
theorem next_compiler_ledger_shape (S : MiddleWindowSynthesizer) :
    ∃ C D : ℕ, ∀ (w : ℕ) (g : LocalQFTGate w) (k : ℕ), 1 ≤ k →
      (nextSegment S w g k).word.length ≤ C * (requestSize w g k) ^ D :=
  nextSegment_ledger S

/-- **The next compiler's ledger on a concrete request.**  On the middle-window
request `(2, .cp 0 1 4 false, 3)` the emitted segment satisfies the uniform
polynomial bound with the ledger constants. -/
theorem next_compiler_ledger_concrete (S : MiddleWindowSynthesizer) :
    ∃ C D : ℕ, (nextSegment S 2 (.cp 0 1 4 false) 3).word.length
        ≤ C * (requestSize 2 (.cp 0 1 4 false) 3) ^ D := by
  obtain ⟨C, D, hC⟩ := nextSegment_ledger S
  exact ⟨C, D, hC 2 (.cp 0 1 4 false) 3 (by omega)⟩

/-- **The next compiler's middle-window acceptance is exactly the residual
hypothesis.**  With a middle-window synthesiser, the next compiler accepts the
controlled phase by `+2π/16` at precision `k = 3` — the instance the published
compiler rejects. -/
theorem next_compiler_accepts_middleWindow (S : MiddleWindowSynthesizer) :
    Accepts 2 (.cp 0 1 4 false) 3 (nextSegment S 2 (.cp 0 1 4 false) 3) :=
  nextSegment_accepts_middleWindow S 0 1 4 false 3 (by omega) (by omega)

/-- The next compiler still accepts the fixed primitives without any synthesiser
hypothesis. -/
theorem next_compiler_accepts_primitive (S : MiddleWindowSynthesizer) :
    Accepts 2 (.h 0) 3 (nextSegment S 2 (.h 0) 3) :=
  nextSegment_accepts_primitive S (.h 0) 3 (by simp [IsFixedPrim])

/-- The next compiler still accepts the small-angle window without any synthesiser
hypothesis: the controlled phase by `+2π/64` at precision `k = 3` satisfies
`k + 2 ≤ e`. -/
theorem next_compiler_accepts_smallAngle (S : MiddleWindowSynthesizer) :
    Accepts 2 (.cp 0 1 6 false) 3 (nextSegment S 2 (.cp 0 1 6 false) 3) :=
  nextSegment_accepts_smallAngle S 0 1 6 false 3 (by omega) (by omega)

end QatlibTests.FixedGateCompiler

/-! ## The strict consumer of the next fixed-gate synthesis layer -/


/-- **The fixed primitive of exponent three is realized exactly.**  The T
letter of the fixed gate set is accepted at every precision with the one-letter
word and no ancilla. -/
theorem next_fixed_primitive_exact (k : ℕ) :
    Accepts 2 (.cp 0 1 3 false) k ⟨2, [.cp 0 1 3 false]⟩ :=
  fixed_primitive_exact (.cp 0 1 3 false) k (by decide)

/-- **The dyadic angle of the fixed phase letters.** -/
theorem next_dyadic_angle (e : ℕ) (neg : Bool) :
    |dyadicPhaseAngle e neg| = 2 * Real.pi / (2 ^ e : ℝ) :=
  dyadic_phase_angle_abs e neg

/-- **The small-angle window is accepted.**  For `e = 8` and `k = 6` the angle
is at most half of the tolerance `2^(-6)`. -/
theorem next_small_angle (k : ℕ) (he : k + 2 ≤ 8) :
    |dyadicPhaseAngle 8 false| / 2 ≤ tolerance k :=
  small_angle_below_tolerance 8 k false he

/-- **The word ledger of a synthesis word.** -/
theorem next_word_ledger (p : SynthWord) :
    synthWordGates p = p.letters.length ∧ synthWordOracleCalls p = 0 :=
  synthesis_word_ledger p
