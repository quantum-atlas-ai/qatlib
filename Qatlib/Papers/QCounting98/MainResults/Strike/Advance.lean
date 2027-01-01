/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Attempt

@[expose] public section

/-!
# One-step failure accounting for a verified address or an early stop
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Strike

open Real (pi sqrt)
open scoped ENNReal
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Search
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

open Finset hiding pi

omit [DecidableEq X] [Nonempty X] in
/-- Only the failed search incurs a new error term. The continuation may
depend arbitrarily on the address returned in the successful branch. -/
theorem bind_step {Y : Type} (p : PMF (Option X)) (q : Option X → PMF Y)
    (b : Y) (e : ℝ≥0∞) (h : ∀ x, some x ∈ p.support → 1 ≤ q (some x) b + e) :
    1 ≤ (p.bind q) b + e + p none := by
  have hp : ∑ x, p x = 1 := (hasSum_fintype p).unique (PMF.hasSum_coe_one p)
  have hb (o : Option X) : p o ≤ p o * q o b + p o * e + if o = none then p o else 0 := by
    cases o with
    | none => simp only [ite_true]; exact le_add_self
    | some x =>
      simp only [reduceCtorEq, ite_false, add_zero, ← mul_add]
      by_cases hx : some x ∈ p.support
      · exact le_mul_of_one_le_right zero_le (h x hx)
      · rw [PMF.mem_support_iff] at hx
        simp [not_not.mp hx]
  have hs := sum_le_sum (s := univ) (fun x _ => hb x)
  have he : (∑ o : Option X, if o = none then p o else 0) = p none := by
    rw [sum_eq_single none]
    · simp
    · intro o _ ho
      simp [ho]
    · simp
  rw [hp, sum_add_distrib, sum_add_distrib, ← sum_mul, hp, one_mul, he] at hs
  rwa [PMF.bind_apply, tsum_fintype]

end Qatlib.Papers.QCounting98.MainResults.Strike
