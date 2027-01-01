/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Precision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The final integer success guarantee for the adaptive approximate counter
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

variable {ε : ℝ} {t : ℕ} {d : (m : ℕ) → Fin m → ℤ}

/-- Strict precision below 1/3 removes any ambiguity from the source
rounding tolerance of 2/3 in the small-error regime. -/
theorem rounding (e : 0 < ε) (hd : permissible N d) (z : Fin M)
    (h : |estimate N z - t| < tolerance ε t / 3) :
    |(d M z:ℝ) - t| ≤ ε * t := by
  have hl : |(d M z:ℝ) - t| < 2/3 + tolerance ε t/3 :=
    lt_of_le_of_lt (abs_sub_le _ (estimate N z) _) (add_lt_add_of_le_of_lt (hd M z) h)
  rcases le_total (ε * t) 1 with hi|hi
  · rw [tolerance, max_eq_left hi] at hl
    have hx : (-1:ℤ) < d M z - t := by
      exact_mod_cast (show (-1:ℝ) < (d M z:ℝ) - (t:ℤ) by
        push_cast
        linarith only [(abs_lt.mp hl).1])
    have hy : d M z - t < (1:ℤ) := by
      exact_mod_cast (show (d M z:ℝ) - (t:ℤ) < (1:ℝ) by
        push_cast
        linarith only [(abs_lt.mp hl).2])
    have he : d M z = (t:ℤ) := by omega
    rw [he,Int.cast_natCast,sub_self,abs_zero]
    positivity
  · rw [tolerance, max_eq_right hi] at hl
    linarith only [hl,hi]

/-- Conditional success for the actual last count, at the resolution
selected by the record of earlier measurements. -/
def finish (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (b : Bool) (r : Record N ε) : ℝ :=
  chance (counting hN S (resolution_two e u b r)) (fun z =>
    |(d (resolution b r) z:ℝ) - S.card| ≤ ε * S.card)

theorem good_precision (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (b : Bool) (r : Record N ε) (hr : reliable S r) :
    nextCor4Window (resolution b r) 1 N S.card < tolerance ε S.card / 3 := by
  apply accurate (threshold_pos _ _) (resolution_two e u b r)
  have hs := selected_one e u r
  exact (mul_le_mul_of_nonneg_left (enough hN S e u r hr)
    (by positivity : 0 ≤ 10*pi)).trans (grid_range (zero_le_one.trans hs) b).1

theorem final_good (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (hd : permissible N d) (b : Bool) (r : Record N ε) (hr : reliable S r) :
    8 / pi^2 ≤ finish hN S e u d b r := by
  have hm := resolution_two e u b r
  have he : 8 / pi^2 ≤
      chance (counting hN S hm) (close N (resolution b r) 1 S.card) := by
    unfold chance close estimate counting mass
    exact nextCountingWindow_mass hN S _ hm
  apply he.trans
  unfold finish
  refine subevent _ (fun z hz => rounding e hd z ?_)
  exact lt_of_le_of_lt hz (good_precision hN S e u b r hr)

/-- The success probability integrates over the full finite law, not
only over preliminary estimates that meet their lower bounds. -/
def success (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (b : Bool) : ℝ :=
  (law hN S e u).expect (finish hN S e u d b)

theorem constant_success : (2:ℝ)/3 < 8 / pi^2 * (19/20:ℝ)^3 := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < pi^2)]
  nlinarith only [Real.pi_lt_d4, Real.pi_pos]

/-- The relative-error assertion of Theorem 18 holds for every
mark count, including the dense branch, with either final rounding
rule for the grid and every permitted integer decoder. -/
theorem accuracy (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (hd : permissible N d) (b : Bool) :
    2/3 < success hN S e u d b := by
  have hl := mul_le_mul_of_nonneg_left (success_mass hN S e u)
    (by positivity : 0 ≤ 8 / pi^2)
  exact lt_of_lt_of_le constant_success (hl.trans (restrict_lower (law hN S e u) (reliable S)
    (f:=finish hN S e u d b) (fun _ => positive_chance _ _) (final_good hN S e u hd b)))

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
