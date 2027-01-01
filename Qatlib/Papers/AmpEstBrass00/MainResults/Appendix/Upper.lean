/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Charges
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Scale
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.ProposalMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected upper bound for the executed query budget
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open BHMTTh17

variable {N M k : ℕ}

variable {ε : ℝ}

theorem pilot_average (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (h : 1 / (3 * (N:ℝ)) < ε) :
    (law hN S e u).expect (fun r => (spent N r.1:ℝ) + 2 * (complementGrid ε:ℝ)) ≤
      9384 * target N S.card ε := by
  have hc : S.card ≤ N := by simpa using S.card_le_univ
  rw [combine, fixed_average]
  linarith only [spent_average hN S e u, pilot_bound N S.card e u,
    complement_cost e u, inverse_cost hN hc h e]

theorem capped_cost (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1) (b : Bool) (r : Record N ε) :
    (fallbackCost r:ℝ) + (resolution b r:ℝ) ≤ 270 * proposal r := by
  have hl : selected r ≤ proposal r := by
    unfold selected selectScale
    split
    · exact min_le_left _ _
    · exact le_rfl
  have hf : (fallbackCost r:ℝ) ≤ 228 * proposal r := by
    unfold fallbackCost
    split
    · rename_i h
      push_cast
      linarith only [h,(rough_grid hN).2]
    · push_cast
      linarith only [proposal_one e u r]
  linarith only [hl,hf,resolution_cost e u b r]

theorem rough_cost (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1) (b : Bool) (r : Record N ε) :
    (fallbackCost r:ℝ) + (resolution b r:ℝ) ≤
      270 * sqrt N + 42 * (rescue N r.2.2:ℝ) := by
  have hl : selected r ≤ sqrt N + (rescue N r.2.2:ℝ) := by
    unfold selected selectScale
    split
    · exact (min_le_right _ _).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    · rename_i h
      exact (le_of_not_gt h).trans (le_add_of_nonneg_right (by positivity))
  have hf : (fallbackCost r:ℝ) ≤ 228 * sqrt N := by
    unfold fallbackCost
    split
    · push_cast
      linarith only [(rough_grid hN).2]
    · push_cast
      positivity
  linarith only [hl,hf,resolution_cost e u b r]

theorem final_average (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (b : Bool) :
    (law hN S e u).expect (fun r => (fallbackCost r:ℝ) + (resolution b r:ℝ)) ≤
      9720000 * target N S.card ε := by
  rcases lt_or_ge (ε * S.card) 1 with h | h
  · have hc : S.card ≤ N := by simpa using S.card_le_univ
    obtain ⟨hn,ht⟩ := exact_cost_scale N hN hc e h
    apply le_trans (average_bound _ (rough_cost hN e u b))
    rw [combine, fixed_average, scale_average]
    linarith only [hn,ht,fallback_mean hN S e u,target_nonneg N S.card e]
  · have hc : 0 < S.card := by
      by_contra! hz
      norm_num [Nat.eq_zero_of_le_zero hz] at h
    have ht := (compare_size N S.card e).2
    rw [tolerance,max_eq_right h] at ht
    apply le_trans (average_bound _ (capped_cost hN e u b))
    rw [scale_average]
    linarith only [ht,proposal_mean hN S e u hc]

theorem cost_upper (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (h : 1 / (3 * (N:ℝ)) < ε) (b : Bool) :
    (law hN S e u).expect (fun r => (cost b r:ℝ)) ≤
      9729384 * target N S.card ε := by
  have hsum := add_le_add (pilot_average hN S e u h) (final_average hN S e u b)
  rw [← combine] at hsum
  simpa only [cost, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_assoc,
    ← add_mul,show (9384:ℝ)+9720000=9729384 by norm_num] using hsum

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
