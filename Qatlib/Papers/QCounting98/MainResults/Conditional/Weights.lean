/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Slice
public import Qatlib.Papers.QCounting98.MainResults.Conditional.Moment
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact data-outcome probabilities of the controlled Grover state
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

/-- Every computation of the good branch uses the same gate, including
when it is read in the middle of the Count program. -/
theorem good_weight (U : Preparation N) (F : Fin N → Bool)
    (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card) :
    ∑ x ∈ sourceMarked F, weight P U F x = meanSin P (phase N (sourceMarked F).card) := by
  let θ := pi * phase N (sourceMarked F).card
  have hl : 0 < θ := mul_pos Real.pi_pos (phase_pos hp ht)
  have hu : θ < pi/2 := by
    unfold θ
    nlinarith [Real.pi_pos, (phase_range U.pos ht).2.1]
  have ha := (initial U F).trans (phase_probability U.pos ht).symm
  unfold weight meanSin
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun m _ => ?_
  have hg := (prepared_aa_actual_circuit _ U.index (sourceMarked F) m.val U.unitary).2.2.2
  have hs := prepared_aa_born_success _ U.index (sourceMarked F) θ m.val U.unitary hl hu ha
  rw [hg] at hs
  change _ = sin ((2*(m.val:ℝ)+1)*θ)^2 / _
  rw [← hs]
  simp only [MeasureProb, BornProb, wave, beforeFourier, power_block, norm_mul, mul_pow,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← mul_sum, div_eq_mul_inv, mul_comm]

/-- The weights of all data outcomes sum to one. -/
theorem total_weight (hP : 0 < P) (U : Preparation N) (F : Fin N → Bool) :
    ∑ x, weight P U F x = 1 := by
  obtain ⟨_, hn, _, hu⟩ := prepared_aa_reflection_and_access _ U.index (sourceMarked F) U.unitary
  have hs : Normalized (beforeFourier P U.gate U.index F) :=
    normalized_applyGate (controlledPowers_unitary _ hu)
      (normalized_tensorState (normalized_uniform (by simpa)) hn)
  rw [Normalized, Fintype.sum_prod_type] at hs
  unfold weight wave
  rwa [sum_comm]

/-- The complementary branch includes every failed data label. -/
theorem bad_weight (hP : 0 < P) (U : Preparation N) (F : Fin N → Bool)
    (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card) :
    ∑ x ∈ (sourceMarked F)ᶜ, weight P U F x =
      1-meanSin P (phase N (sourceMarked F).card) := by
  have hs := sum_add_sum_compl (sourceMarked F) (weight P U F)
  rw [total_weight hP U F, good_weight U F ht hp] at hs
  linarith

end Qatlib.Papers.QCounting98.MainResults.Conditional
