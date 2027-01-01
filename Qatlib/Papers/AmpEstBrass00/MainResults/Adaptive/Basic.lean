/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Loop
public import Qatlib.Papers.AmpEstBrass00.MainResults.Basic.Theorem15
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Basic Approx_Count with a switchable zero check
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
open Qatlib.Papers.AmpEstBrass00.MainResults.Basic

variable {N M k : ℕ}


variable {ε : ℝ}

theorem last_grid_valid (e : 0 < ε) (u : ε ≤ 1) (s : ℕ) :
    2 ≤ basicApproxCountFinalM ε s :=
  (valid_grid s).trans (final_large e u s)

def isZero {m : ℕ} (z : Fin m) := z.val = 0

/-- The source always takes the last reading. With the check enabled,
at the cap only, test the next dyadic count before paying for it. -/
def basicEnd (N : ℕ) (e : 0 < ε) (u : ε ≤ 1) (d : (m : ℕ) → Fin m → ℤ)
    (test : Bool) (s : ℕ) :=
  let next := decode d _ (last_grid_valid e u s)
  if test = true ∧ s = basicApproxCountLoopCap N then
    Routine.measure false (checkGrid N) (valid N) fun z =>
      if isZero z then .emit 0 else next
  else next

def basic (N : ℕ) (e : 0 < ε) (u : ε ≤ 1) (d : (m : ℕ) → Fin m → ℤ)
    (test : Bool) :=
  loop N (basicEnd N e u d test) 0 (basicApproxCountLoopCap N)

theorem missed_label (hN : 0 < N) (S : Finset (Fin N)) :
    chance (counting hN S (valid N)) (fun i => isZero i) = miss hN S := by
  let z : Fin (checkGrid N) := ⟨0,lt_of_lt_of_le (by decide) (valid N)⟩
  have hz : univ.filter (fun i : Fin (checkGrid N) => isZero i) = {z} := by
    ext i
    rw [mem_filter,mem_singleton]
    simp [isZero,Fin.ext_iff,z]
  rw [chance,hz,sum_singleton]
  rfl

theorem zero_check (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (next : Routine) :
    eval hN S p f (.measure false (checkGrid N) (valid N)
      (fun z => if isZero z then .emit 0 else next)) =
      p * checkGrid N + (miss hN S * f 0 + (1 - miss hN S) * eval hN S p f next) := by
  rw [observe]
  simp only [Access.select,Bool.false_eq_true,ite_false,apply_ite (eval hN S p f),eval]
  rw [choose,missed_label]
  ring

def continueRate (hN : 0 < N) (S : Finset (Fin N)) (test : Bool) (ω : History N) :=
  if test then pass hN S ω else 1

theorem basic_end_eval (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (e : 0 < ε) (u : ε ≤ 1) (d : (m : ℕ) → Fin m → ℤ) (test : Bool) (ω : History N) :
    let c := continueRate hN S test ω
    eval hN S p f (basicEnd N e u d test (basicApproxCountStop N ω)) =
      p * ((if test then surcharge ω else 0:ℕ):ℝ) +
      ((1-c)*f 0 + c * eval hN S p f (decode d _ (final_valid e u ω))) := by
  intro c
  cases test
  · simp [basicEnd,c,continueRate]
  · by_cases h : basicApproxCountStop N ω = basicApproxCountLoopCap N
    · simp only [basicEnd,true_and,ite_eq_left h,zero_check,c,continueRate,
        Basic.pass,surcharge,ite_true,sub_sub_cancel]
    · simp [basicEnd,c,continueRate,h,Basic.pass,surcharge]

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
