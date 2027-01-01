/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Readout.Observed

@[expose] public section

/-!
# Measured one-step probability after Eq. (69)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Readout

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {D m q r : ℕ} {t : ℝ} {ρ : Operator D}

variable (L : Lists D m q)

/-- The exact excess over the success parameter is a nonnegative
drift contribution, with its full noncommutative form. -/
theorem step_excess (ht : 0 ≤ t) (hρ : IsDensityOperator ρ) :
    let p := 1/(L.rows t).weight
    let A := L.spec.drift
    observed L t 1 ρ - p = p * t^2 * (A * ρ * Aᴴ).trace.re := by
  intro p A
  have hx : (L.spec.step t ρ).trace =
      1 + (t:ℂ)^2 * (A * ρ * Aᴴ).trace := by
    rw [Spec.step,← trace_gain,cyclic,columns_gram,L.spec.step_gram ht,Matrix.add_mul,
      Matrix.one_mul,Matrix.smul_mul,Matrix.trace_add,hρ.2,Matrix.trace_smul,
      smul_eq_mul,cyclic]
  rw [observed_eq,pow_one,pow_one,hx,Complex.add_re,Complex.one_re,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul]
  unfold p
  ring

/-- Uniform single-step deviation on arbitrary density matrices. -/
theorem measured (ht : 0 ≤ t) (hρ : IsDensityOperator ρ) :
    let p := 1/(L.rows t).weight
    0 ≤ observed L t 1 ρ - p ∧ observed L t 1 ρ - p ≤ (t*L.scale)^2 := by
  intro p
  let A := L.spec.drift
  have hn : ρ.traceNorm = 1 := by
    simpa [hρ.2] using! congrArg Complex.re hρ.1.traceNorm_eq_trace
  have hp : 0 ≤ p := (one_div_pos.mpr (L.weight_pos ht)).le
  have hu : p ≤ 1 := (div_le_one (L.weight_pos ht)).mpr (L.weight_ge ht)
  have hb : (A * ρ * Aᴴ).trace.re ≤ L.scale^2 := by
    refine (Complex.re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
      ((rectangular A A ρ).trans ?_))
    rw [hn,mul_one,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.spec.drift_le.trans L.size_bound) _
  have hs : 0 ≤ (A * ρ * Aᴴ).trace.re :=
    (Complex.nonneg_iff.mp (hρ.1.mul_mul_conjTranspose_same A).trace_nonneg).1
  have he := step_excess L ht hρ
  dsimp only at he
  change observed L t 1 ρ - p = p*t^2*(A * ρ * Aᴴ).trace.re at he
  rw [he,mul_pow]
  exact ⟨by positivity,mul_le_mul (mul_le_of_le_one_left (sq_nonneg t) hu) hb hs (sq_nonneg _)⟩

/-- Measured form of Eq. (69), with an explicit uniform remainder. -/
theorem expansion (ht : 0 ≤ t) (hρ : IsDensityOperator ρ) :
    0 ≤ observed L t 1 ρ - (1-2*t*L.scale) ∧
    observed L t 1 ρ - (1-2*t*L.scale) ≤ 5*(t*L.scale)^2 := by
  have h := measured L ht hρ
  dsimp only at h
  have e := L.parameter_remainder ht
  constructor
  · linarith only [h.1,e.1]
  · linarith only [h.2,e.2]

end Qatlib.Papers.LindbladSim16.MainResults.Readout
