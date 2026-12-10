/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.CenterShare

@[expose] public section

/-!
# Failure probability for the local and total fraction tests

Lemma 4.6 of [ApersEtAl22] combines a first-moment bound with
concentration. The proof applies to the full common center sample
and a family of marked sub-neighborhoods. The two required fraction
inequalities then also hold on the noncenters used by contraction.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators

namespace Qatlib.Papers.StarCut22.MainResults

/-- A union of a finite family of events has mass at most the sum of their masses. -/
theorem finite_union_mass {X I : Type*} [Fintype X] [Fintype I] (p : FinDist X)
    (E : I → X → Prop) [∀ i, DecidablePred (E i)] [DecidablePred (fun x => ∃ i, E i x)] :
    eventMass p (fun x => ∃ i, E i x) ≤ ∑ i, eventMass p (E i) := by
  classical
  simp only [eventMass, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i x => if E i x then p.prob x else 0)]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ∃ i, E i x
  · obtain ⟨i, hi⟩ := h
    rw [ite_eq_left ⟨i, hi⟩]
    have hsingle := Finset.single_le_sum
      (f := fun j => if E j x then p.prob x else 0)
      (fun j _ => by by_cases hh : E j x <;> simp [hh, p.nonneg x]) (Finset.mem_univ i)
    simpa only [ite_eq_left hi] using hsingle
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => by split <;> simp [(p.nonneg x)]

private theorem finite_markov_eight {X : Type*} [Fintype X] [DecidableEq X] (p : FinDist X)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (h : p.expect f ≤ 2) :
    eventMass p (fun x => 8 < f x) ≤ 1/4 := by
  have hmul : 8 * eventMass p (fun x => 8 < f x) ≤ p.expect f := by
    rw [eventMass, Finset.mul_sum, FinDist.expect]
    calc
      _ ≤ ∑ x with 8 < f x, p.prob x * f x := by
        apply Finset.sum_le_sum
        intro x hx
        rw [mul_comm 8]
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2.le (p.nonneg x)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => mul_nonneg (p.nonneg x) (hf x))
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem sampled_count_nonneg (S : Finset V) (ω : V → Bool) : 0 ≤ sampledCount S ω :=
  Finset.sum_nonneg fun v _ => by split <;> norm_num

/-- The simultaneous bound on the bad local fraction of a fixed
neighborhood, allowing the lower-count and upper-count failure events. -/
theorem sampled_local_fraction_tail (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (U S : Finset V) (hhalf : 2 * (S.card : ℝ) ≤ U.card) :
    eventMass (centerSample p h₀ h₁) (fun ω => (2/3 : ℝ) < sampledCount S ω / sampledCount U ω) ≤
      Real.exp (-(p * U.card) / 200) + Real.exp (-(p * U.card) / 125) := by
  let P : FinDist (V → Bool) := centerSample p h₀ h₁
  let low (ω : V → Bool) := sampledCount U ω ≤ (9/10) * p * U.card
  let high (ω : V → Bool) := (3/5) * p * U.card ≤ sampledCount S ω
  have hlow := center_count_below_ninety p h₀ h₁ U
  have hhigh : eventMass P high ≤ Real.exp (-(p * U.card) / 125) := by
    refine (center_count_upper p h₀ h₁ S _ (9/50) (by norm_num)).trans ?_
    have hbd : Real.exp (9/50 : ℝ) ≤ 6/5 := by
      have h := Real.exp_bound' (x := 9/50) (n := 5) (by norm_num) (by norm_num) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h ⊢
      linarith
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hhalf h₀
    have h2 := mul_le_mul_of_nonneg_left hbd (mul_nonneg (Nat.cast_nonneg S.card) h₀)
    nlinarith only [h1, h2]
  calc
    _ ≤ eventMass P (fun ω => low ω ∨ high ω) := by
      apply eventMass_mono
      intro ω hω
      by_cases h : low ω
      · exact Or.inl h
      · right
        have ht : (9/10) * p * U.card < sampledCount U ω := lt_of_not_ge h
        have hpos : 0 < sampledCount U ω := (by positivity : 0 ≤ (9/10) * p * U.card).trans_lt ht
        have hprod := (lt_div_iff₀ hpos).mp hω
        have hlimit := mul_lt_mul_of_pos_left ht (by norm_num : (0 : ℝ) < 2/3)
        change (3/5) * p * U.card ≤ sampledCount S ω
        nlinarith only [hprod, hlimit]
    _ ≤ eventMass P low + eventMass P high := eventMass_or_le P low high
    _ ≤ _ := add_le_add hlow hhigh

/-- The failure probability of the simultaneous fraction tests is
bounded by one quarter and the sum of the local concentration tails. -/
theorem center_fraction_failure (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (U S : V → Finset V)
    (hsubset : ∀ v, S v ⊆ U v) (hhalf : ∀ v, 2 * ((S v).card : ℝ) ≤ (U v).card)
    (hsum : ∑ v, ((S v).card : ℝ) / (U v).card ≤ 2) :
    eventMass (centerSample p h₀ h₁) (fun ω =>
        (∃ v, (2/3 : ℝ) < sampledCount (S v) ω / sampledCount (U v) ω) ∨
          8 < ∑ v, sampledCount (S v) ω / sampledCount (U v) ω) ≤
      (∑ v, (Real.exp (-(p * (U v).card) / 200) + Real.exp (-(p * (U v).card) / 125))) + 1/4 := by
  classical
  let P : FinDist (V → Bool) := centerSample p h₀ h₁
  let frac (v : V) (ω : V → Bool) := sampledCount (S v) ω / sampledCount (U v) ω
  have hsumBound : P.expect (fun ω => ∑ v, frac v ω) ≤ 2 := by
    rw [expect_sum]
    exact (Finset.sum_le_sum fun v _ => expected_sample_fraction_le p h₀ h₁ (U v) (S v) (hsubset v)).trans hsum
  have hnonneg (ω : V → Bool) : 0 ≤ ∑ v, frac v ω :=
    Finset.sum_nonneg fun v _ => div_nonneg (sampled_count_nonneg _ _) (sampled_count_nonneg _ _)
  refine (eventMass_or_le P (fun ω => ∃ v, (2/3 : ℝ) < frac v ω) (fun ω => 8 < ∑ v, frac v ω)).trans ?_
  apply add_le_add _ (finite_markov_eight P _ hnonneg hsumBound)
  exact (finite_union_mass P (fun v ω => (2/3 : ℝ) < frac v ω)).trans
    (Finset.sum_le_sum fun v _ => sampled_local_fraction_tail p h₀ h₁ (U v) (S v) (hhalf v))

/-- The mass of an event and its complement sums to one. -/
theorem event_complement {X : Type*} [Fintype X] (p : FinDist X)
    (E : X → Prop) [DecidablePred E] :
    eventMass p E + eventMass p (fun x => ¬ E x) = 1 := by
  rw [eventMass, eventMass, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← p.sum_one]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : E x <;> simp [h]

/-- With the baseline cut fractions and a center density of at least
`1200 log(n)` expected neighbors per vertex, the local and total
fraction tests hold with probability at least two thirds. -/
theorem center_fraction_success (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (U S : V → Finset V)
    (hn : 2 ≤ Fintype.card V)
    (hsubset : ∀ v, S v ⊆ U v) (hhalf : ∀ v, 2 * ((S v).card : ℝ) ≤ (U v).card)
    (hsum : ∑ v, ((S v).card : ℝ) / (U v).card ≤ 2)
    (hdensity : ∀ v, 1200 * Real.log (Fintype.card V : ℝ) ≤ p * (U v).card) :
    2/3 ≤ eventMass (centerSample p h₀ h₁) (fun ω =>
          (∀ v, sampledCount (S v) ω / sampledCount (U v) ω ≤ 2/3) ∧
            (∑ v, sampledCount (S v) ω / sampledCount (U v) ω) ≤ 8) := by
  classical
  let P : FinDist (V → Bool) := centerSample p h₀ h₁
  let n := (Fintype.card V : ℝ)
  let frac (v : V) (ω : V → Bool) := sampledCount (S v) ω / sampledCount (U v) ω
  let bad (ω : V → Bool) := (∃ v, (2/3 : ℝ) < frac v ω) ∨ 8 < ∑ v, frac v ω
  have hn' : 2 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hnpos : 0 < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hexp : Real.exp (-6 * Real.log n) = (n^6)⁻¹ := by
    rw [show (-6 : ℝ) * Real.log n = -(6 * Real.log n) by ring, Real.exp_neg,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hnpos]
  have ht (v : V) :
      Real.exp (-(p * (U v).card) / 200) + Real.exp (-(p * (U v).card) / 125) ≤
        2 * (n^6)⁻¹ := by
    have hv : 1200 * Real.log n ≤ p * (U v).card := hdensity v
    have hl : Real.exp (-(p * (U v).card) / 200) ≤ (n^6)⁻¹ := by
      rw [← hexp]
      exact Real.exp_le_exp.mpr (by linarith only [hv])
    have hr : Real.exp (-(p * (U v).card) / 125) ≤ (n^6)⁻¹ := by
      rw [← hexp]
      exact Real.exp_le_exp.mpr (by linarith only [hv, hlog])
    linarith only [hl, hr]
  have htSum :
      (∑ v, (Real.exp (-(p * (U v).card) / 200) + Real.exp (-(p * (U v).card) / 125))) ≤ 1/16 := by
    calc
      _ ≤ ∑ _ : V, 2 * (n^6)⁻¹ := Finset.sum_le_sum (fun v _ => ht v)
      _ = 2 / n^5 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← show n = Fintype.card V from rfl]
        field_simp [hnpos.ne']
      _ ≤ 1/16 := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn' (5 : ℕ)
        apply (div_le_iff₀ (pow_pos hnpos _)).mpr
        norm_num at hpow
        linarith only [hpow]
  have hbad := center_fraction_failure p h₀ h₁ U S hsubset hhalf hsum
  have hsumP := event_complement P bad
  have hequiv : (fun ω => ¬ bad ω) = (fun ω =>
    (∀ v, frac v ω ≤ 2/3) ∧ (∑ v, frac v ω) ≤ 8) := by
    funext ω
    simp [bad]
  have hbad' : eventMass P bad ≤ 1/16 + 1/4 := hbad.trans (_root_.add_le_add htSum le_rfl)
  refine (show (2/3 : ℝ) ≤ eventMass P (fun ω => ¬ bad ω) by
    linarith only [hsumP, hbad']).trans ?_
  apply eventMass_mono
  intro ω hω
  exact (congrFun hequiv ω).mp hω

end Qatlib.Papers.StarCut22.MainResults
