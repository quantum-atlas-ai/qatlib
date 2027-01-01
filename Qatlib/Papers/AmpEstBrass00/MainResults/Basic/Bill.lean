/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Basic.Guard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Costs of Basic Approx_Count with an extra zero test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Basic

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}

variable {ε : ℝ}

/-- The test is only paid on histories that reached the cap. -/
def surcharge (ω : History N) : ℕ :=
  if basicApproxCountStop N ω = basicApproxCountLoopCap N then checkGrid N else 0

/-- Mean charge before reading the possible extra test result. -/
def charge (hN : 0 < N) (S : Finset (Fin N)) (ε : ℝ) (ω : History N) :=
  (spent N ω:ℝ) + (surcharge ω:ℝ) +
    pass hN S ω * (basicApproxCountFinalM ε (basicApproxCountStop N ω):ℝ)

/-- Average over the complete distribution of loop histories. -/
def checkedCost (hN : 0 < N) (S : Finset (Fin N)) (ε : ℝ) :=
  (doubling hN S).expect (charge hN S ε)

theorem surcharge_le (e : 0 < ε) (u : ε ≤ 1) (ω : History N) :
    surcharge ω ≤ basicApproxCountFinalM ε (basicApproxCountStop N ω) := by
  apply le_trans _ (final_large e u _)
  unfold surcharge checkGrid
  split
  · rename_i h
    rw [h]
  · exact Nat.zero_le _

theorem charge_le (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (ω : History N) : charge hN S ε ω ≤ 2 * (basicApproxCountTotalCost N ε ω:ℝ) := by
  have hs : (surcharge ω:ℝ) ≤ (basicApproxCountFinalM ε (basicApproxCountStop N ω):ℝ) :=
    by exact_mod_cast surcharge_le e u ω
  have hp := mul_le_of_le_one_left
    (Nat.cast_nonneg (α:=ℝ) (basicApproxCountFinalM ε (basicApproxCountStop N ω)))
    (pass_range hN S ω).2
  change _ ≤ 2 * ((spent N ω + basicApproxCountFinalM ε (basicApproxCountStop N ω):ℕ):ℝ)
  rw [Nat.cast_add,charge]
  linarith only [hp,hs,Nat.cast_nonneg (α:=ℝ) (spent N ω)]

theorem charge_ge (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card)
    (ε : ℝ) (ω : History N) :
    15/16 * (basicApproxCountTotalCost N ε ω:ℝ) ≤ charge hN S ε ω := by
  have hp := mul_le_mul_of_nonneg_right (pass_lower hN S ht ω)
    (Nat.cast_nonneg (α:=ℝ) (basicApproxCountFinalM ε (basicApproxCountStop N ω)))
  change 15/16 * ((spent N ω + basicApproxCountFinalM ε (basicApproxCountStop N ω):ℕ):ℝ) ≤ _
  rw [Nat.cast_add,charge]
  linarith only [hp,Nat.cast_nonneg (α:=ℝ) (spent N ω),Nat.cast_nonneg (α:=ℝ) (surcharge ω)]

theorem nonempty_compare (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card)
    (e : 0 < ε) (u : ε ≤ 1) :
    15/16 * originalCost hN S ε ≤ checkedCost hN S ε ∧
    checkedCost hN S ε ≤ 2 * originalCost hN S ε := by
  unfold checkedCost originalCost
  rw [← scale_average,← scale_average]
  exact ⟨average_bound _ (charge_ge hN S ht ε),average_bound _ (charge_le hN S e u)⟩

theorem empty_charge (hN : 0 < N) (ε : ℝ) :
    checkedCost hN ∅ ε =
      (doubling hN ∅).expect (fun ω => (spent N ω:ℝ)) + (checkGrid N:ℝ) := by
  have hh : checkedCost hN ∅ ε =
      (doubling hN ∅).expect (fun ω => (spent N ω:ℝ) + (checkGrid N:ℝ)) := by
    refine sum_congr rfl fun ω _ => ?_
    rcases ((doubling hN ∅).nonneg ω).eq_or_lt with h|h
    · simp only [← h,zero_mul]
    · rw [charge,pass_empty hN ω h,zero_mul,add_zero,surcharge,ite_eq_left (empty_stop hN ω h)]
  rw [hh,combine,fixed_average]

theorem empty_scale (hN : 0 < N) (ε : ℝ) :
    4 * sqrt N ≤ checkedCost hN ∅ ε ∧ checkedCost hN ∅ ε ≤ 2000 * sqrt N := by
  have hm : 0 ≤ (doubling hN ∅).expect (fun ω => (spent N ω:ℝ)) :=
    nonnegative_mean _ fun _ => by positivity
  have hb := basic_mean hN ∅
  rw [pilotScale,card_empty,ite_eq_left rfl] at hb
  have hz : checkedCost hN ∅ ε =
      (doubling hN ∅).expect (fun ω => (spent N ω:ℝ) + (surcharge ω:ℝ)) := by
    refine sum_congr rfl fun ω _ => ?_
    rcases ((doubling hN ∅).nonneg ω).eq_or_lt with h|h
    · simp only [← h,zero_mul]
    · rw [charge,pass_empty hN ω h,zero_mul,add_zero]
  constructor
  · rw [empty_charge]
    exact (check_size hN).trans (le_add_of_nonneg_left hm)
  · rw [hz]
    apply le_trans _ hb
    refine average_bound _ fun ω => ?_
    rw [basicApproxCountTotalCost,Nat.cast_add]
    exact add_le_add le_rfl (by exact_mod_cast surcharge_le (ε:=1) (by norm_num) le_rfl ω)

end Qatlib.Papers.AmpEstBrass00.MainResults.Basic
