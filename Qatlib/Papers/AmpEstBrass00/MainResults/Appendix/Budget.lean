/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A matching access lower bound for this algorithm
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

/-- On reliable records the last call alone already pays the required order. -/
theorem reliable_cost (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (b : Bool) (r : Record N ε) (hr : reliable S r) :
    7 * target N S.card ε ≤ (pathMarks (calls b r):ℝ) := by
  have hl := zero_le_one.trans (selected_one e u r)
  have hg : 30 * selected r ≤ (resolution b r:ℝ) := by
    apply le_trans _ (grid_range hl b).1
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) hl
  have hb : target N S.card ε ≤ 2 * selected r :=
    (compare_size N S.card e).1.trans ((between _ _ (threshold_pos _ _)).2.trans
      (mul_le_mul_of_nonneg_left (enough hN S e u r hr) (by norm_num)))
  have hlast : (resolution b r:ℝ) ≤ (2:ℝ) * (pathMarks (calls b r):ℝ) := by
    have hp := (charged hN e u b r).2
    have hd : resolution b r ≤ cost b r := Nat.le_add_left _ _
    exact_mod_cast hd.trans hp
  linarith only [hg,hb,hl,hlast]

/-- Uniform in N, t and the precision.  The lower bound concerns the actual
execution of this particular algorithm, not all possible counting algorithms. -/
theorem cost_order (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (h : 1 / (3 * (N:ℝ)) < ε) (b : Bool) :
    6 * target N S.card ε ≤
      (law hN S e u).expect (fun r => (pathMarks (calls b r):ℝ)) ∧
    (law hN S e u).expect (fun r => (pathMarks (calls b r):ℝ)) ≤
      (law hN S e u).expect (fun r => (cost b r:ℝ)) ∧
    (law hN S e u).expect (fun r => (cost b r:ℝ)) ≤
      9729384 * target N S.card ε := by
  refine ⟨?_, average_bound _ (fun r => by exact_mod_cast (charged hN e u b r).1),
    cost_upper hN S e u h b⟩
  have ht := target_nonneg N S.card e
  have hm := mul_le_mul_of_nonneg_left (success_mass hN S e u)
    (by positivity : 0 ≤ 7 * target N S.card ε)
  apply le_trans _ (hm.trans (restrict_lower (law hN S e u) (reliable S)
    (f:=fun r => (pathMarks (calls b r):ℝ)) (fun _ => by positivity)
    (reliable_cost hN S e u b)))
  linarith only [ht]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
