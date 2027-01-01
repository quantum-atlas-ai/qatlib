/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Pilot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The stopping rule when no marked inputs exist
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

variable {N M k : ℕ}

theorem empty_observation (hN : 0 < N) (ω : History N)
    (hp : 0 < (doubling hN ∅).prob ω) (l : Fin (basicApproxCountLoopCap N)) :
    basicApproxCountObserved N ω l = 0 := by
  have hi : 0 < (basicApproxCountLoopLaw hN ∅ l).prob (ω l) := by
    refine lt_of_le_of_ne ((basicApproxCountLoopLaw hN ∅ l).nonneg _) ?_
    intro h
    exact hp.ne' (show basicApproxCountPrefixWeight hN ∅ ω = 0 from
      prod_eq_zero (mem_univ l) h.symm)
  have hl : 2 ≤ 2 * 2 ^ l.val := by
    have ht : 0 < (2:ℕ)^l.val := by positivity
    omega
  exact estimate_zero N (empty_label hN hl (ω l) hi)

theorem empty_stop (hN : 0 < N) (ω : History N)
    (hp : 0 < (doubling hN ∅).prob ω) :
    basicApproxCountStop N ω = basicApproxCountLoopCap N := by
  have he : Fin.find? (fun i : Fin (basicApproxCountLoopCap N) =>
      decide (basicApproxCountObserved N ω i ≠ 0)) = none :=
    Fin.find?_eq_none_iff.mpr fun l => by simp [empty_observation hN ω hp l]
  simp only [basicApproxCountStop, he]

theorem empty_first (hN : 0 < N) (ω : History N) (hp : 0 < (doubling hN ∅).prob ω) :
    sqrt N ≤ (nextApproxCountL1 ω : ℝ) := by
  rw [nextApproxCountL1, empty_stop hN ω hp]
  apply le_trans _ (Nat.le_ceil _)
  have hi := basicApproxCountLoopCap_power N hN
  have hl := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 9 * pi by linarith [Real.pi_gt_three])
    (show 0 ≤ (2:ℝ)^basicApproxCountLoopCap N by positivity)
  linarith only [hi,hl,Real.sqrt_nonneg N]

/-- The first proposal is reliable on every nonempty population,
and the whole doubling prefix is executed on an empty population. -/
theorem pilot_success (hN : 0 < N) (S : Finset (Fin N)) :
    19/20 ≤ chance (doubling hN S)
      (fun ω => pilotScale N S.card ≤ (nextApproxCountL1 ω:ℝ)) := by
  rcases Nat.eq_zero_or_pos S.card with h|h
  · have he := card_eq_zero.mp h
    subst S
    let p := doubling hN ∅
    have hh : chance p (fun ω => 0 < p.prob ω) = 1 := by
      rw [chance, ← p.sum_one]
      apply sum_subset (subset_univ _)
      intro i hi hout
      have hr : ¬0 < p.prob i := fun h => hout (mem_filter.mpr ⟨hi,h⟩)
      exact le_antisymm (le_of_not_gt hr) (p.nonneg i)
    refine le_trans (show (19:ℝ)/20 ≤ chance p (fun ω => 0 < p.prob ω) by rw [hh]; norm_num)
      (subevent p ?_)
    intro ω hω
    simpa only [pilotScale, card_empty, ite_true] using empty_first hN ω hω
  · refine (first_success hN S h).trans (subevent _ ?_)
    intro ω hz
    rw [pilotScale, ite_eq_right h.ne']
    linarith only [hz,Real.sqrt_nonneg ((N:ℝ)/S.card)]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
