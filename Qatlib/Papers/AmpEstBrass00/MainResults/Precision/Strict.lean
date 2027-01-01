/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.Fallback
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Records
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict events for the two measured scales in Appendix A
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


open Finset hiding pi
variable {N : ℕ} {ε : ℝ}

/-- The cap gives a strict lower bound for the empty-set pilot. -/
theorem first_empty (hN : 0 < N) (ω : History N)
    (hp : 0 < (doubling hN ∅).prob ω) : sqrt N < (nextApproxCountL1 ω:ℝ) := by
  rw [nextApproxCountL1,empty_stop hN ω hp]
  apply lt_of_lt_of_le _ (Nat.le_ceil _)
  have h := basicApproxCountLoopCap_power N hN
  have hi := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three] : 1 ≤ 9*pi)
    (show 0 ≤ (2:ℝ)^basicApproxCountLoopCap N by positivity)
  linarith only [hi,h,show 0 < sqrt N by positivity]

theorem pilot_strict (hN : 0 < N) (S : Finset (Fin N)) :
    19/20 ≤ chance (doubling hN S)
      (fun ω => sqrt ((N:ℝ)/(S.card+1)) < (nextApproxCountL1 ω:ℝ)) := by
  rcases Nat.eq_zero_or_pos S.card with h|h
  · obtain rfl := card_eq_zero.mp h
    let p := doubling hN ∅
    have hp : chance p (fun ω => 0 < p.prob ω) = 1 := by
      rw [← p.sum_one]
      apply sum_subset (subset_univ _)
      intro i hi hout
      have hr : ¬0 < p.prob i := fun h => hout (mem_filter.mpr ⟨hi,h⟩)
      exact le_antisymm (le_of_not_gt hr) (p.nonneg i)
    refine le_trans (show (19:ℝ)/20 ≤ chance p (fun ω => 0 < p.prob ω) by
      rw [hp]; norm_num) (subevent p ?_)
    intro ω hω
    simpa only [card_empty,Nat.cast_zero,zero_add,div_one] using first_empty hN ω hω
  · refine (pilot_success hN S).trans (subevent _ ?_)
    intro ω hω
    rw [pilotScale,ite_eq_right h.ne'] at hω
    apply lt_of_lt_of_le _ hω
    exact Real.sqrt_lt_sqrt (by positivity)
      (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith))

theorem second_strict (hN : 0 < N) (S : Finset (Fin N)) (hε : 0 < ε) (hu : ε ≤ 1) :
    19/20 ≤ chance (pairLaw hN S (complement_two hε hu))
      (fun z => ratio ε N S.card < second ε N z) := by
  refine (two_samples hN S (complement_two hε hu)).trans (subevent _ ?_)
  intro z hz
  rcases lt_or_ge (S.card:ℝ) (ε*N) with h|h
  · apply lt_of_lt_of_le _ (factor_pos ε N z)
    have hh : (S.card:ℝ)/(ε*N) < 1 := (div_lt_one (by positivity)).mpr h
    simpa only [ratio,Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) hh
  · have he := nextApproxCountL2_lower_relative hε hN (by positivity : 0 ≤ (S.card:ℝ))
      (close_quarter hε h (within S) hz.1) (close_quarter hε h (within S) hz.2)
    unfold ratio second
    linarith only [he]

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
