/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Random site schedules with tracking only in the aggregate

For a random prefix drawn before the initial bits, the checkpoint error
may be computed after averaging all the histories with the same future.
A second independent random draw can then choose the continuation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]

/-- Distribution at the split, after averaging the earlier choices. -/
def mixed (p : Ω → ℝ) (l : Ω → List (Trial n)) (z : State n) :=
  ∑ i, p i * checkpoint (l i) z

/-- The mixed checkpoint law has unit mass. -/
theorem mixed_total {p : Ω → ℝ} (hp : ∑ i, p i = 1) (l : Ω → List (Trial n)) :
    ∑ z, mixed p l z = 1 := by
  unfold mixed
  rw [sum_comm]
  simp only [← mul_sum,checkpoint_total,mul_one,hp]

/-- Averaging the split bound permits a single error on the actual
mixed checkpoint law. -/
theorem mixed_split (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (l : Ω → List (Trial n))
    (r : List (Trial n)) : (∑ i, p i * initial (l i ++ r)) ≤
      (∑ i, p i * initial (l i)) + value (mixed p l) (extra [] r) := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (split_bound (l i) r) (hp i))).trans_eq ?_
  simp only [mul_add,sum_add_distrib,value,mixed,sum_mul,mul_sum,mul_assoc]
  exact congrArg _ sum_comm

/-- For a fixed cold continuation, only the averaged distribution of
the hot histories needs to track the Gibbs law of the crossing bath. -/
theorem mixed_bound {t : ℕ} (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (a : Ω → List (Trial n)) (d : Ω → Trial n) (hc : ∀ i, Cooling (a i))
    (hw : ∀ i, ∀ c ∈ a i, Real.exp (-1) ≤ c.bath.rate)
    (ha : ∀ i, (a i).length + 1 ≤ t) (r : List (Trial n))
    (hr : ∀ c ∈ r, c.bath.rate ≤ 1/2) (hv : r.length ≤ t) {x : ℝ}
    (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    (∑ i, p i * initial ((a i ++ [d i]) ++ r)) ≤
      cost n t + error x (mixed p (fun i => a i ++ [d i])) := by
  let l (i) := a i ++ [d i]
  let q := (3*r.length+2:ℝ)*(9/10:ℝ)^n
  have he (i) : initial (l i) ≤ cost n t - q := by
    apply le_sub_iff_add_le.mpr
    exact (add_le_add (crossing _ (hc i) (hw i) (d i)) le_rfl).trans (combine n (ha i) hv)
  have hs := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (he i) (hp i))
  rw [← sum_mul,ht,one_mul] at hs
  refine (mixed_split p hp l r).trans ?_
  refine (add_le_add hs (cold r hx hu hr (mixed_total ht l))).trans_eq ?_
  unfold q l
  ring

/-- Independent finite randomization of the continuation leaves the
single mixed-law error unchanged. In particular it need not be small
conditional on each of the earlier site sequences. -/
theorem independent {t : ℕ} (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (a : Ω → List (Trial n)) (d : Ω → Trial n) (hc : ∀ i, Cooling (a i))
    (hw : ∀ i, ∀ c ∈ a i, Real.exp (-1) ≤ c.bath.rate)
    (ha : ∀ i, (a i).length+1 ≤ t)
    (q : Λ → ℝ) (hq : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1)
    (r : Λ → List (Trial n)) (hr : ∀ j, ∀ c ∈ r j, c.bath.rate ≤ 1/2)
    (hv : ∀ j, (r j).length ≤ t) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    (∑ j, q j * ∑ i, p i * initial ((a i ++ [d i]) ++ r j)) ≤
      cost n t + error x (mixed p (fun i => a i ++ [d i])) := by
  refine (sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (mixed_bound p hp ht a d hc hw ha (r j) (hr j) (hv j) hx hu)
      (hq j))).trans_eq ?_
  rw [← sum_mul,hs,one_mul]

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
