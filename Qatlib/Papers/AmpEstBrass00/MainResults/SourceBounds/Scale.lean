/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Theorem18
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two query scales in Equation (17)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds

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


variable {N t : ℕ} {ε : ℝ}

/-- Equation (17) on positive counts. At zero the singular first term
is discarded and the symmetric fallback gives a finite extension. -/
def auxiliary (N t : ℕ) (ε : ℝ) :=
  if t = 0 then exactCountRough N t else
    min (1 / sqrt ε * sqrt ((N:ℝ)/t) *
      (1 + sqrt (((N:ℝ)-t)/(ε*N)))) (exactCountRough N t)

theorem fallback_lower (ht : t ≤ N) (he : 0 < ε) :
    target N t ε / 2 ≤ exactCountRough N t := by
  have h := (compare_size N t he).1.trans (between N t (threshold_pos ε t)).2
  linarith only [h,rescue_dominates N ht ε]

theorem auxiliary_interior (hN : 0 < N) (hp : 0 < t) (ht : t ≤ N) (he : 0 < ε) :
    auxiliary N t ε = min (demand N t (ε*t)) (exactCountRough N t) := by
  rw [auxiliary,ite_eq_right hp.ne',← proposal_scale hN hp ht he,pilotScale,ite_eq_right hp.ne']
  rfl

/-- The floor-based scale and the minimum in Equation (17) are within
a factor of two uniformly, even when the tolerance times t crosses one. -/
theorem equation17 (hN : 0 < N) (ht : t ≤ N) (he : 0 < ε) :
    nextApproxCountScale N t ε / 2 ≤ auxiliary N t ε ∧
      auxiliary N t ε ≤ 2 * nextApproxCountScale N t ε := by
  rw [← source_size]
  have hl := fallback_lower ht he
  rcases Nat.eq_zero_or_pos t with hz|hp
  · subst t
    rw [auxiliary,ite_eq_left rfl]
    exact ⟨hl,(exact_cost_scale _ hN ht he (by simp)).2⟩
  rw [auxiliary_interior hN hp ht he]
  have hh := compare_size N t he
  constructor
  · refine le_min ?_ hl
    have hm := demand_mono N t (by positivity : 0 < ε*(t:ℝ))
      (show ε*(t:ℝ) ≤ tolerance ε t from le_max_right _ _)
    linarith only [hm,hh.1,target_nonneg N t he]
  · rcases lt_or_ge (ε*(t:ℝ)) 1 with hx|hx
    · exact (min_le_right _ _).trans (exact_cost_scale _ hN ht he hx).2
    · apply (min_le_left _ _).trans
      simpa only [tolerance,max_eq_right hx] using hh.2

end Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds
