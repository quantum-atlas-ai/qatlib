/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.Strict
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The lower event at the end of Step 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Precision

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17

variable {M : ℕ}


variable {N : ℕ} {ε : ℝ}

/-- The real threshold for the first proposal in the proof of Theorem 18. -/
def target (N t : ℕ) (ε : ℝ) :=
  1 / sqrt ε * sqrt ((N:ℝ)/(t+1)) * (1 + ratio ε N ((N:ℝ)-t))

theorem first_threshold (hN : 0 < N) (S : Finset (Fin N)) (he : 0 < ε)
    (r : Record N ε)
    (hp : sqrt ((N:ℝ)/(S.card+1)) < (nextApproxCountL1 r.1:ℝ))
    (hs : ratio ε N Sᶜ.card < second ε N r.2.1) :
    target N S.card ε < proposal r := by
  rw [first_formula,target,← other S]
  have hr : 0 ≤ ratio ε N Sᶜ.card := Real.sqrt_nonneg _
  have h₁ := mul_lt_mul_of_pos_left hp (by positivity : 0 < 1 / sqrt ε)
  exact (mul_lt_mul_of_pos_right h₁ (by positivity : 0 < 1 + ratio ε N Sᶜ.card)).trans
    (mul_lt_mul_of_pos_left (by linarith) (lt_trans (by positivity) h₁))

/-- If the computed first scale does not trigger Step 4, the first
strict bound already suffices. Otherwise use both strict bounds. -/
theorem select_strict (N : ℕ) {a b x y : ℝ} (ha : x < a) (hb : y < b) :
    min x y < selectScale N a b := by
  unfold selectScale
  split
  · exact lt_min (lt_of_le_of_lt (min_le_left _ _) ha)
      (lt_of_le_of_lt (min_le_right _ _) hb)
  · exact lt_of_le_of_lt (min_le_left _ _) ha

/-- The strict lower event used on page 30 holds with probability
above 0.85. This event alone does not give the smaller error on page 31. -/
theorem lower_event (hN : 0 < N) (S : Finset (Fin N)) (he : 0 < ε) (hu : ε ≤ 1) :
    0.85 < chance (law hN S he hu) (fun r =>
      min (target N S.card ε) (exactCountRough N S.card) < selected r) := by
  have h₁ := pilot_strict hN S
  have h₂ := second_strict hN Sᶜ he hu
  have h₃ := fallback_strict hN S
  have hr : 0 ≤ (19/20:ℝ) := by norm_num
  have ht : 0 ≤ (35/36:ℝ) := by norm_num
  have h := both_lower _ _ hr (mul_nonneg hr ht) h₁ (both_lower _ _ hr ht h₂ h₃)
  apply lt_of_lt_of_le (by norm_num : (0.85:ℝ) < 19/20*(19/20*(35/36)))
  apply h.trans
  apply subevent
  intro r h
  exact select_strict N (first_threshold hN S he r h.1 h.2.1) h.2.2

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
