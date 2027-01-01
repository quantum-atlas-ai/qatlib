/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Prefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dyadic scale and the cost of the actually executed loop prefix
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

/-- Total comparison slots on the executed prefix. -/
def spent (N : ℕ) (ω : History N) : ℕ :=
  ∑ l : Fin (basicApproxCountLoopCap N),
    if l.val < basicApproxCountStop N ω then 2 * 2^l.val else 0

/-- The natural scale for the first estimate, including the empty input. -/
def pilotScale (N t : ℕ) : ℝ :=
  if t = 0 then sqrt N else sqrt ((N:ℝ)/t)

theorem first_pos (N : ℕ) (ω : History N) : 1 ≤ nextApproxCountL1 ω :=
  Nat.ceil_pos.mpr (by positivity : (0:ℝ) < 9 * pi * 2^basicApproxCountStop N ω)

theorem pilot_comparison (N : ℕ) (ω : History N) :
    spent N ω + nextApproxCountL1 ω ≤ basicApproxCountTotalCost N 1 ω := by
  unfold basicApproxCountTotalCost spent nextApproxCountL1 basicApproxCountFinalM
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [Real.pi_gt_three]

theorem first_success (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card) :
    19/20 ≤ chance (doubling hN S) (fun ω =>
      (18/5) * sqrt ((N:ℝ)/S.card) ≤ (nextApproxCountL1 ω:ℝ)) := by
  obtain ⟨θ,hθ,_,ha,hb,hc⟩ := basicApproxCount_angle hN S ht
  obtain ⟨n,hn,hu,hs⟩ := basicApproxCount_threshold N hN θ hθ hb
  have hz : 19/20 ≤ chance (doubling hN S) (prefixZero N n) := by
    rcases hs with h|h
    · subst n
      have he : chance (doubling hN S) (prefixZero N 0) = 1 := by
        have he : prefixZero N 0 = fun _ => True := by
          funext ω
          simp [prefixZero]
        rw [he]
        simp [chance, FinDist.sum_one]
      rw [he]
      norm_num
    · exact le_trans (by norm_num : (19:ℝ)/20 ≤ 24/25)
        (lower_prefix hN S hθ ha (show n ≤ basicApproxCountLoopCap N by omega) h)
  refine hz.trans (subevent _ ?_)
  intro ω hω
  exact nextApproxCountL1_lower hN S ht θ hθ hc n hn ω hω hu

theorem basic_mean (hN : 0 < N) (S : Finset (Fin N)) :
    (doubling hN S).expect (fun ω => (basicApproxCountTotalCost N 1 ω:ℝ)) ≤
      2000 * pilotScale N S.card := by
  have h := bhmt_basic_approx_count_expected_cost N S hN 1 (by norm_num) le_rfl
  by_cases hS : S.card = 0
  · rw [pilotScale, ite_eq_left hS]
    refine (h.1 hS).2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num
    nlinarith only [Real.pi_pos, Real.pi_lt_four]
  · rw [pilotScale, ite_eq_right hS]
    simpa only [one_div, inv_one, mul_one] using! (h.2 (Nat.pos_of_ne_zero hS)).2

/-- The bound accounts for the doubling calls as well as the scale
L₁ used to choose the final resolution. -/
theorem pilot_mean (hN : 0 < N) (S : Finset (Fin N)) :
    (doubling hN S).expect (fun ω => (spent N ω:ℝ)) +
    (doubling hN S).expect (fun ω => (nextApproxCountL1 ω:ℝ)) ≤
      2000 * pilotScale N S.card := by
  rw [← combine]
  apply le_trans _ (basic_mean hN S)
  exact average_bound _ (fun ω => by exact_mod_cast pilot_comparison N ω)

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
