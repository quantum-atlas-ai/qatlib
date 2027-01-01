/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Reach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite summation formula for the first-stop record
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Foundations.QueryWordCore.Circuit
open BHMTTh17 AmplitudeReadoutRefined

variable {N M k : ℕ}


def stepChange (p : ℝ) (F : ℕ → ℝ) (i : ℕ) :=
  p * (grid i:ℝ) + (F (i+1)-F i)

theorem steps (ω : History N) (f : ℕ → ℝ) :
    (∑ l : Fin (basicApproxCountLoopCap N),
        if l.val < basicApproxCountStop N ω then f l.val else 0) =
      ∑ i ∈ range (basicApproxCountStop N ω), f i := by
  have hu := stop_cap ω
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if i < basicApproxCountStop N ω then f i else 0),← sum_filter]
  have hh : (range (basicApproxCountLoopCap N)).filter
      (fun i => i < basicApproxCountStop N ω) = range (basicApproxCountStop N ω) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [hh]

theorem spent_steps (ω : History N) :
    (spent N ω:ℝ) = ∑ i ∈ range (basicApproxCountStop N ω), (grid i:ℝ) := by
  rw [← steps ω (fun i => (grid i:ℝ)),spent,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [grid]

theorem spent_tail (ω : History N) (p : ℝ) (F : ℕ → ℝ) :
    p * spent N ω + F (basicApproxCountStop N ω) =
      F 0 + ∑ l : Fin (basicApproxCountLoopCap N),
        if prefixZero N l.val ω then stepChange p F l.val else 0 := by
  have hs : (∑ l : Fin (basicApproxCountLoopCap N),
        if prefixZero N l.val ω then stepChange p F l.val else 0) =
      ∑ i ∈ range (basicApproxCountStop N ω), stepChange p F i := by
    rw [← steps ω (stepChange p F)]
    exact sum_congr rfl fun l _ => by simp only [reaches ω l.isLt]
  rw [hs,spent_steps]
  simp only [stepChange,sum_add_distrib,← mul_sum,sum_range_sub]
  ring

theorem record_sum (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (F : ℕ → ℝ) :
    (doubling hN S).expect (fun ω => p * spent N ω + F (basicApproxCountStop N ω)) =
      F 0 + ∑ i ∈ range (basicApproxCountLoopCap N),
        survival hN S i * stepChange p F i := by
  simp_rw [spent_tail]
  rw [combine,fixed_average]
  congr 1
  rw [FinDist.expect]
  simp_rw [mul_sum]
  rw [sum_comm,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [survival,chance,sum_filter,sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  split <;> simp

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
