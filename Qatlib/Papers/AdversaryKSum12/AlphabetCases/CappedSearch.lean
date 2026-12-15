/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.SearchStopping.NoMarkDecision.BudgetedFind
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Repeated verified search for a capped multiplicity

[BelovsSpalek2012], §1, collects at most a fixed number of indices of each input value.
A fresh bounded Grover search at each stage excludes all earlier outputs. The branch
weights below are the verified search law including timeouts, for any marked set.
-/

@[expose] public section

set_option autoImplicit false
open Qatlib.Concepts.SearchStopping.NoMarkDecision

namespace Qatlib.Papers.AdversaryKSum12.AlphabetCases

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The mark predicate at a stage of the scan excludes already retained indices. -/
def remainingMark (a seen : Finset I) (i : I) : Bool := decide (i ∈ a ∧ i ∉ seen)

/-- Insert the fresh address returned by a search; a timeout leaves the sample as it was. -/
def recordPick (seen : Finset I) : Option I → Finset I
  | none => seen
  | some i => insert i seen

/-- Marginal probability of an optional output of one budgeted search. -/
noncomputable def pickMass (a seen : Finset I) (budget : ℕ) (o : Option I) : ℝ :=
  findEventMass (remainingMark a seen) budget (fun r => r.1 = o)

/-- The output marginal sums to one including the timeout outcome. -/
private theorem sum_pickMass (hI : 0 < Fintype.card I) (a seen : Finset I) (b : ℕ) :
    (∑ o, pickMass a seen b o) = 1 := by
  classical
  rw [← (find_event_law hI (remainingMark a seen) b).2]
  unfold pickMass findEventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro trials _
  cases h : (runTrials trials).1 <;> simp [h]

/-- Backward evaluation of a terminal score over the actual sequence of fresh search
outcomes. Each stage uses the set retained along its own history. -/
noncomputable def scanScore (a : Finset I) (b : ℕ) (score : Finset I → ℝ) :
    ℕ → Finset I → ℝ
  | 0, seen => score seen
  | k+1, seen => ∑ o, pickMass a seen b o * scanScore a b score k (recordPick seen o)

/-- A nonnegative terminal score has nonnegative mass after any number of search stages. -/
theorem scanScore_nonneg (hI : 0 < Fintype.card I) (a : Finset I) (b : ℕ)
    (s : Finset I → ℝ) (hs : ∀ f, 0 ≤ s f) (k : ℕ) (seen : Finset I) :
    0 ≤ scanScore a b s k seen := by
  induction k generalizing seen with
  | zero => exact hs _
  | succ k ih =>
    exact Finset.sum_nonneg fun o _ => mul_nonneg ((find_event_law hI _ _).1 _) (ih _)

/-- Fresh bounded searches produce normalized laws even though successive mark predicates
depend on earlier outcomes. -/
theorem scanScore_total (hI : 0 < Fintype.card I) (a : Finset I) (b k : ℕ) (seen : Finset I) :
    scanScore a b (fun _ => 1) k seen = 1 := by
  induction k generalizing seen with
  | zero => rfl
  | succ k ih => simpa only [scanScore, ih, mul_one] using sum_pickMass hI a seen b

/-- Starting from verified positions, the probability of obtaining exactly the capped
multiplicity after `k` more stages is at least the product of the per-stage success bounds. -/
theorem scanScore_capped (hI : 0 < Fintype.card I) (a : Finset I) (b k : ℕ)
    (seen : Finset I) (hseen : seen ⊆ a) :
    (1 - (3/4 : ℝ) ^ budgetTrials I b) ^ k ≤
      scanScore a b (fun s => if s.card = min (seen.card + k) a.card then 1 else 0) k seen := by
  classical
  let η := (3/4 : ℝ) ^ budgetTrials I b
  have hη : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  induction k generalizing seen with
  | zero => simp [scanScore, min_eq_left (Finset.card_le_card hseen)]
  | succ k ih =>
    let ok : Option I → Prop := fun o => match o with
      | none => a ⊆ seen
      | some i => i ∈ a ∧ i ∉ seen
    let goodWeight := fun o : Option I => if ok o then pickMass a seen b o else 0
    have hok : 1-η ≤ ∑ o, if ok o then pickMass a seen b o else 0 := by
      have hbad (i : I) (h : ¬ (i ∈ a ∧ i ∉ seen)) : pickMass a seen b (some i) = 0 :=
        find_unmarked_mass_zero hI _ _ i (by simpa [remainingMark] using h)
      have heq (i : I) : goodWeight (some i) = pickMass a seen b (some i) := by
        by_cases h : i ∈ a ∧ i ∉ seen <;> simp [goodWeight, ok, h, hbad i]
      change 1 - η ≤ ∑ o, goodWeight o
      rw [Fintype.sum_option]
      simp only [heq]
      have htotal := sum_pickMass hI a seen b
      rw [Fintype.sum_option] at htotal
      by_cases ha : a ⊆ seen
      · simpa [goodWeight,ok,ha,htotal] using (sub_le_self 1 hη0)
      · obtain ⟨i, hia, hin⟩ := Finset.not_subset.mp ha
        have hfalse := find_false_empty_le hI (remainingMark a seen) b
          ⟨i, by simp [remainingMark, hia, hin]⟩
        change pickMass a seen b none ≤ η at hfalse
        simp only [goodWeight, ok, ite_eq_right ha, zero_add]
        linarith
    let score : Finset I → ℝ := fun s => if s.card = min (seen.card + (k+1)) a.card then 1 else 0
    have hs (s : Finset I) : 0 ≤ score s := by simp [score]; positivity
    have htail (o : Option I) (ho : ok o) :
        (1-η)^k ≤ scanScore a b score k (recordPick seen o) := by
      cases o with
      | none =>
        have eq := Finset.Subset.antisymm hseen (show a ⊆ seen from ho)
        subst a
        simpa [score, recordPick, min_eq_right (Nat.le_add_right _ _)] using ih seen (by rfl)
      | some i =>
        obtain ⟨hia, hin⟩ : i ∈ a ∧ i ∉ seen := ho
        have hi := ih (insert i seen) (Finset.insert_subset hia hseen)
        dsimp only [score, recordPick]
        rw [Finset.card_insert_of_notMem hin, Nat.add_right_comm seen.card 1 k, Nat.add_assoc] at hi
        exact hi
    change (1-η)^(k+1) ≤ ∑ o, pickMass a seen b o * scanScore a b score k (recordPick seen o)
    calc
      _ = (1-η) * (1-η)^k := pow_succ' _ _
      _ ≤ (∑ o, if ok o then pickMass a seen b o else 0) * (1-η)^k :=
        mul_le_mul_of_nonneg_right hok (pow_nonneg (sub_nonneg.mpr hη) _)
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro o _
        by_cases ho : ok o
        · rw [ite_eq_left ho]
          exact mul_le_mul_of_nonneg_left (htail o ho) ((find_event_law hI _ _).1 _)
        · rw [ite_eq_right ho, zero_mul]
          exact mul_nonneg ((find_event_law hI _ _).1 _) (scanScore_nonneg hI _ _ _ hs _ _)

/-- A terminal score is the average of its values under the distribution of final sets.
This permits independent scans for different symbols to be combined without discarding timeouts. -/
theorem scanScore_expand (a : Finset I) (b k : ℕ) (seen : Finset I) (score : Finset I → ℝ) :
    scanScore a b score k seen =
      ∑ s, scanScore a b (fun u => if u = s then 1 else 0) k seen * score s := by
  classical
  induction k generalizing seen with
  | zero => simp [scanScore]
  | succ k ih =>
    simp only [scanScore]
    conv_lhs => arg 2; ext o; rw [ih]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

/-- Joint mass of the final sets obtained by independently running the adaptive
occurrence scan for each group symbol. -/
noncomputable def symbolScanMass {G : Type} [Fintype G] [DecidableEq G] (x : I → G)
    (b k : ℕ) (out : G → Finset I) : ℝ :=
  ∏ g, scanScore (Finset.univ.filter fun i => x i = g) b (fun s => if s = out g then 1 else 0) k ∅

/-- Every trajectory output has nonnegative mass under independent symbol scans. -/
theorem symbolScan_nonneg {G : Type} [Fintype G] [DecidableEq G] (x : I → G)
    (hI : 0 < Fintype.card I) (b k : ℕ) (out : G → Finset I) :
    0 ≤ symbolScanMass x b k out := by
  exact Finset.prod_nonneg fun _ _ => scanScore_nonneg hI _ _ _ (fun s => by split_ifs <;> norm_num) _ _

/-- All tuples of final sets, including those arising from premature timeouts,
have joint mass one. -/
theorem symbolScan_total {G : Type} [Fintype G] [DecidableEq G] (x : I → G)
    (hI : 0 < Fintype.card I) (b k : ℕ) : ∑ out, symbolScanMass x b k out = 1 := by
  classical
  let mass := fun g (s : Finset I) => scanScore (Finset.univ.filter fun i => x i = g) b
    (fun u => if u = s then 1 else 0) k ∅
  change ∑ out : G → Finset I, ∏ g, mass g (out g) = 1
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ mass]
  have h (g : G) := scanScore_expand (Finset.univ.filter fun i => x i = g) b k ∅ (fun _ => 1)
  simp only [mul_one, scanScore_total hI] at h
  simp [mass, fun g => (h g).symm]

/-- The probability that every estimated multiplicity is correct is at least the
product bound for `k·|G|` successive verified search stages. -/
theorem symbolScan_capped {G : Type} [Fintype G] [DecidableEq G] (x : I → G)
    (hI : 0 < Fintype.card I) (b k : ℕ) :
    (1 - (3/4 : ℝ) ^ budgetTrials I b) ^ (k * Fintype.card G) ≤
      ∑ out : G → Finset I, if ∀ g, (out g).card = min k ((Finset.univ.filter fun i => x i = g).card)
        then symbolScanMass x b k out else 0 := by
  classical
  let a := fun g : G => Finset.univ.filter fun i => x i = g
  let mass := fun g (s : Finset I) => scanScore (a g) b (fun u => if u = s then 1 else 0) k ∅
  let ok := fun g (s : Finset I) => s.card = min k (a g).card
  have prob (g : G) : (1 - (3/4 : ℝ) ^ budgetTrials I b) ^ k ≤
      ∑ s, if ok g s then mass g s else 0 := by
    have hc := scanScore_capped hI (a g) b k ∅ (Finset.empty_subset _)
    simp only [Finset.card_empty, zero_add] at hc
    rw [scanScore_expand] at hc
    simpa [mass,ok,mul_ite] using hc
  have hp : 0 ≤ (1 - (3/4 : ℝ) ^ budgetTrials I b) ^ k :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _
  calc
    _ = ∏ _g : G, (1 - (3/4 : ℝ) ^ budgetTrials I b) ^ k := by simp [pow_mul]
    _ ≤ ∏ g : G, ∑ s, if ok g s then mass g s else 0 :=
      Finset.prod_le_prod₀ (fun _ _ => hp) (fun g _ => prob g)
    _ = ∑ out : G → Finset I, ∏ g, if ok g (out g) then mass g (out g) else 0 := by
      rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ
        (fun g s => if ok g s then mass g s else 0)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro out _
      rw [Fintype.prod_ite_zero]
      rfl

end Qatlib.Papers.AdversaryKSum12.AlphabetCases
