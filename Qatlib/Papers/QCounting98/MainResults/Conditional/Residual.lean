/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Outcome

@[expose] public section

/-!
# The residual norm after observing an actual search-register address in Step 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N : ℕ}

open Qatlib.Foundations.BornMetrics.EventProbability

/-- The state after Step 3 and the positive Fourier transform of Step 4. -/
def measured (P : ℕ) (U : Preparation N) (F : Fin N → Bool) (x : Fin N) :=
  ApplyGate (TensorGate (QFTMatrix P) (1 : Matrix (Fin N) (Fin N) ℂ))
    (PostMeasure (beforeFourier P U.gate U.index F) (univ ×ˢ {x}))

/-- The residual vector on the complement of the desirable raw labels. -/
def residual (P : ℕ) (U : Preparation N) (F : Fin N → Bool) (f : ℝ) (x : Fin N) :=
  Collapse (measured P U F x) (outside P f ×ˢ univ)

/-- The mass in the conditioning denominator is the squared norm of the
slice, as computed from the actual controlled powers. -/
theorem marginal (U : Preparation N) (F : Fin N → Bool) (x : Fin N) :
    MeasureProb (beforeFourier P U.gate U.index F) (univ ×ˢ {x}) = weight P U F x := by
  simp [weight, wave, MeasureProb, BornProb]

/-- The post-measurement state is a scaled clock slice tensored with the
basis label of the measured address. -/
theorem branch (U : Preparation N) (F : Fin N → Bool) (x : Fin N) :
    PostMeasure (beforeFourier P U.gate U.index F) (univ ×ˢ {x}) =
      TensorState ((sqrt (weight P U F x) : ℂ)⁻¹ • wave P U F x) (Ket x) := by
  funext p
  obtain ⟨m, i⟩ := p
  rw [PostMeasure, marginal, collapse_apply]
  by_cases hi : i = x
  · simp [hi, wave, TensorState, Qatlib.Foundations.PureStateMath.Ket]
  simp [hi, Ne.symm hi, TensorState, Qatlib.Foundations.PureStateMath.Ket]

/-- The residual squared norm equals the ratio of joint failure mass to
the probability of observing the particular address. -/
theorem residual_sq (U : Preparation N) (F : Fin N → Bool) (f : ℝ) (x : Fin N) :
    ∑ y, ‖residual P U F f x y‖ ^ 2 = loss P U F f x / weight P U F x := by
  have hw : 0 ≤ weight P U F x := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [residual, sum_normSq_collapse, measured, branch, applyGate_tensorGate, applyGate_one,
    measureProb_tensorState_left (normalized_ket _)]
  rw [ApplyGate, Matrix.mulVec_smul, measureProb_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hw, div_eq_mul_inv, mul_comm]
  rfl

/-- The strict residual estimate in the proof of Theorem 5, before
averaging over data outcomes. It holds for good and bad data labels alike. -/
theorem two_fifths (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card)
    (x : Fin N) :
    let f := (P:ℝ)*phase N (sourceMarked F).card
    0 < MeasureProb (beforeFourier P U.gate U.index F) (univ ×ˢ {x}) ∧
      Normalized (measured P U F x) ∧
      ∑ y, ‖residual P U F f x y‖ ^ 2 < 2/5 := by
  intro f
  obtain ⟨hw,hr⟩ := each V U F hP ht hp x
  have hh := (marginal U F x).trans_gt hw
  rw [residual_sq]
  exact ⟨hh, normalized_applyGate (tensorGate_unitary (qftMatrix_unitary V.pos) (by simp))
    (normalized_postMeasure hh), hr⟩

end Qatlib.Papers.QCounting98.MainResults.Conditional
