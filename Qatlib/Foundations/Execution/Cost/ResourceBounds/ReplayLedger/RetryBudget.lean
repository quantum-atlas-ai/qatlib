/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Cost.ResourceBounds.CostLedger.ExecutionTrace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Event costs of a stopped replay

Every attempt starts in the same situation and has the same success probability. A stopped
event trace records either a sequence of failures followed by the first success or the
exhaustion of the attempt cap. The ledger prices the events of these traces, allowing successes
and failures to have different costs. Exhaustion includes the entire last failure trace.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.ResourceBounds.ReplayLedger

open CostLedger Finset
open scoped BigOperators

variable {E : Type*}

/-- The additive price of the observed events in order. -/
noncomputable def eventCost (price : E → ℝ) (events : List E) : ℝ :=
  (events.map price).sum

/-- Appending two event traces adds their prices. -/
@[simp] theorem eventCost_append (price : E → ℝ) (xs ys : List E) :
    eventCost price (xs ++ ys) = eventCost price xs + eventCost price ys := by
  simp [eventCost]

/-- A trace has nonnegative price when each event has nonnegative price. -/
theorem eventCost_nonneg (price : E → ℝ) (hprice : ∀ e, 0 ≤ price e) (xs : List E) :
    0 ≤ eventCost price xs := by
  induction xs with
  | nil => simp [eventCost]
  | cons e rest ih => exact add_nonneg (hprice e) ih

/-- Replaying a trace (k) times charges its price (k) times. -/
@[simp] theorem eventCost_repeatWord (price : E → ℝ) (xs : List E) (k : ℕ) :
    eventCost price (repeatWord xs k) = (k : ℝ) * eventCost price xs := by
  induction k with
  | zero => simp [repeatWord, eventCost]
  | succ k ih =>
    simp [repeatWord, ih, Nat.cast_succ, add_mul, add_comm]

/-- The full trace of an observed first success, or of exhausting all `cap` attempts. -/
def terminalTrace (attempt : Bool → List E) (cap : ℕ) : Option (Fin cap) → List E
  | none => repeatWord (attempt false) cap
  | some i => repeatWord (attempt false) i.val ++ attempt true

/-- The probability of the first success following exactly `i` unsuccessful attempts. -/
noncomputable def firstSuccessMass (p : ℝ) (i : ℕ) : ℝ := (1 - p) ^ i * p

/-- The probability of the specified terminal history, with `none` denoting exhaustion. -/
noncomputable def terminalMass (p : ℝ) (cap : ℕ) : Option (Fin cap) → ℝ
  | none => (1 - p) ^ cap
  | some i => firstSuccessMass p i.val

/-- Every terminal history has nonnegative probability for a valid success probability. -/
theorem terminalMass_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (cap : ℕ)
    (outcome : Option (Fin cap)) : 0 ≤ terminalMass p cap outcome := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  cases outcome with
  | none => exact pow_nonneg hq cap
  | some i => exact mul_nonneg (pow_nonneg hq i.val) hp₀

/-- The first-success masses together with the exhaustion mass sum to one. -/
theorem firstSuccessMass_sum_add_exhaustion (p : ℝ) (cap : ℕ) :
    (∑ i ∈ range cap, firstSuccessMass p i) + terminalMass p cap none = 1 := by
  induction cap with
  | zero => simp [terminalMass]
  | succ k ih =>
    simp only [terminalMass] at ih
    simp only [terminalMass, sum_range_succ, firstSuccessMass, pow_succ]
    calc
      _ = (∑ i ∈ range k, firstSuccessMass p i) + (1 - p) ^ k := by
        unfold firstSuccessMass
        ring
      _ = 1 := ih

/-- Success by the cap has probability one minus the probability of exhausting the cap. -/
theorem firstSuccessMass_sum (p : ℝ) (cap : ℕ) :
    (∑ i ∈ range cap, firstSuccessMass p i) = 1 - (1 - p) ^ cap := by
  have h := firstSuccessMass_sum_add_exhaustion p cap
  change (∑ i ∈ range cap, firstSuccessMass p i) + (1 - p) ^ cap = 1 at h
  linarith

/-- The expected price of the capped replay, summed over first successes and exhaustion. -/
noncomputable def truncatedExpectation (price : E → ℝ) (attempt : Bool → List E)
    (p : ℝ) (cap : ℕ) : ℝ :=
  (∑ i ∈ range cap, firstSuccessMass p i *
      eventCost price (repeatWord (attempt false) i ++ attempt true)) +
    terminalMass p cap none * eventCost price (terminalTrace attempt cap none)

/-- The exact expectation is the expected price of one attempt times the sum of the probabilities
of reaching each attempt. This expression also holds when the cap or success probability is zero. -/
theorem truncatedExpectation_eq (price : E → ℝ) (attempt : Bool → List E) (p : ℝ)
    (cap : ℕ) :
    truncatedExpectation price attempt p cap =
      (∑ i ∈ range cap, (1 - p) ^ i) *
        (p * eventCost price (attempt true) + (1 - p) * eventCost price (attempt false)) := by
  let good := eventCost price (attempt true)
  let bad := eventCost price (attempt false)
  let q := 1 - p
  let charge := p * good + q * bad
  simp only [truncatedExpectation, terminalTrace, terminalMass, eventCost_repeatWord, eventCost_append,
    firstSuccessMass]
  change (∑ i ∈ range cap, q ^ i * p * ((i : ℝ) * bad + good)) +
      q ^ cap * ((cap : ℝ) * bad) = (∑ i ∈ range cap, q ^ i) * charge
  induction cap with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ, pow_succ, Nat.cast_succ]
    calc
      _ = ((∑ i ∈ range k, q ^ i * p * ((i : ℝ) * bad + good)) +
          q ^ k * ((k : ℝ) * bad)) + q ^ k * charge := by
        dsimp only [charge, q]
        ring
      _ = _ := by rw [ih]; ring

/-- For positive success probability, the capped expected price is the uncapped expected price
multiplied by the probability of succeeding by the cap. -/
theorem truncatedExpectation_eq_div (price : E → ℝ) (attempt : Bool → List E)
    {p : ℝ} (hp : 0 < p) (cap : ℕ) :
    truncatedExpectation price attempt p cap =
      (1 - (1 - p) ^ cap) / p *
        (p * eventCost price (attempt true) + (1 - p) * eventCost price (attempt false)) := by
  rw [truncatedExpectation_eq]
  have h := firstSuccessMass_sum p cap
  simp only [firstSuccessMass, ← sum_mul] at h
  rw [(eq_div_iff hp.ne').mpr h]

/-- For positive success probability, the series of expected attempt charges sums to the
uncapped expected price, with the expected one-attempt charge divided by `p`. -/
theorem expectedCharges_hasSum (price : E → ℝ) (attempt : Bool → List E)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    HasSum (fun i : ℕ => (1 - p) ^ i *
      (p * eventCost price (attempt true) + (1 - p) * eventCost price (attempt false)))
      ((p * eventCost price (attempt true) + (1 - p) * eventCost price (attempt false)) / p) := by
  have hq : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp₁)]
    linarith
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_right
    (p * eventCost price (attempt true) + (1 - p) * eventCost price (attempt false))
  simpa only [sub_sub_cancel, div_eq_mul_inv, mul_comm] using h

/-- The sharp supported budget when a failure costs at least as much as a success. At
probability one only the first attempt can occur, and a cap of zero incurs no charge. -/
noncomputable def truncatedWorstBudget (price : E → ℝ) (attempt : Bool → List E)
    (p : ℝ) (cap : ℕ) : ℝ :=
  if cap = 0 then 0
  else if p = 1 then eventCost price (attempt true)
  else (cap : ℝ) * eventCost price (attempt false)

/-- The worst budget is attained by a positive-mass terminal trace and bounds every other
positive-mass trace. This includes success probabilities zero and one. -/
theorem truncatedWorstBudget_exact (price : E → ℝ) (attempt : Bool → List E)
    {p : ℝ} (hp₁ : p ≤ 1) (cap : ℕ)
    (hbad : 0 ≤ eventCost price (attempt false))
    (horder : eventCost price (attempt true) ≤ eventCost price (attempt false)) :
    ∃ outcome, 0 < terminalMass p cap outcome ∧
      eventCost price (terminalTrace attempt cap outcome) =
        truncatedWorstBudget price attempt p cap ∧
      ∀ other, 0 < terminalMass p cap other →
        eventCost price (terminalTrace attempt cap other) ≤ truncatedWorstBudget price attempt p cap :=
    by
  cases cap with
  | zero =>
    refine ⟨none, by simp [terminalMass], by simp [terminalTrace, truncatedWorstBudget], ?_⟩
    intro other _
    cases other with
    | none => simp [terminalTrace, truncatedWorstBudget]
    | some i => exact Fin.elim0 i
  | succ k =>
    by_cases hp : p = 1
    · subst p
      let head : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
      refine ⟨some head, by simp [terminalMass, firstSuccessMass, head],
        by simp [terminalTrace, truncatedWorstBudget, head], ?_⟩
      intro other hmass
      cases other with
      | none => simp [terminalMass] at hmass
      | some i =>
        have hi : i.val = 0 := by
          by_contra hne
          simp [terminalMass, firstSuccessMass, zero_pow hne] at hmass
        simp [terminalTrace, truncatedWorstBudget, hi]
    · have hq : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp₁ hp)
      refine ⟨none, pow_pos hq _, by simp [terminalTrace, truncatedWorstBudget, hp], ?_⟩
      intro other _
      cases other with
      | none => simp [terminalTrace, truncatedWorstBudget, hp]
      | some i =>
        simp only [terminalTrace, eventCost_append, eventCost_repeatWord,
          truncatedWorstBudget, Nat.succ_ne_zero, ite_false, ite_eq_right hp]
        have hi : (i.val : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt i.isLt
        calc
          _ ≤ ((i.val : ℝ) + 1) * eventCost price (attempt false) := by
            rw [add_mul, one_mul]
            exact add_le_add le_rfl horder
          _ ≤ _ := mul_le_mul_of_nonneg_right hi hbad

end Qatlib.Foundations.ResourceBounds.ReplayLedger
