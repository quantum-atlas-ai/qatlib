/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Qatlib.Papers.DistTesting09.MainResults.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict rejection threshold in the distribution uniformity test

The uniformity tester in Section 4 of arXiv:0907.3920v1 is phrased with strict
rejection. Its quantitative analysis can keep that threshold and halve the allowed
absolute error in Eq. (22). The branch and repetition lemmas then quantify
rejection under the measured record-dependent estimator laws.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DistTesting09.AmpEstimation

/-- The strict numerical comparison printed after Eq. (22) is an equality at ε = 1. -/
theorem utest_printed_threshold_equality :
    (1 - (1 : ℝ)^2 / 4) * (1 + (1 : ℝ)^2 / 2) = 1 + (1 : ℝ)^2 / 8 := by norm_num

/-- Halving the estimation tolerance implies strict rejection throughout the stated
positive ε interval, preserving the original threshold. -/
theorem utest_reject_of_estimate {ε base mass estimate : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hbase : 0 < base)
    (hmass : (1+ε^2/2)*base ≤ mass) (herror : |estimate-mass| ≤ mass * ε^2/8) :
    (1+ε^2/8)*base < estimate := by
  have hεsq : ε^2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hweight : 0 ≤ 1 - ε^2/8 := by linarith
  have hlarge := mul_le_mul_of_nonneg_left hmass hweight
  have hlow := (abs_le.mp herror).1
  have hlow' : (1-ε^2/8)*mass ≤ estimate := by nlinarith only [hlow]
  have hgap : 1+ε^2/8 < (1-ε^2/8)*(1+ε^2/2) := by
    have hεsqpos : 0 < ε^2 := sq_pos_of_pos hε
    have hfour : ε^2 * ε^2 ≤ ε^2 * 1 :=
      mul_le_mul_of_nonneg_left hεsq (sq_nonneg _)
    nlinarith only [hfour, hεsqpos]
  calc
    _ < ((1-ε^2/8)*(1+ε^2/2))*base := mul_lt_mul_of_pos_right hgap hbase
    _ = (1-ε^2/8)*((1+ε^2/2)*base) := by ring
    _ ≤ (1-ε^2/8)*mass := hlarge
    _ ≤ estimate := hlow'


open Qatlib.Papers.DistTesting09.MainResults.Defs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

/-- On records with distinct entries, the mass of the selected set equals the sum
of the per-draw probabilities used in the source analysis. -/
theorem distinct_sample_mass {M N : ℕ} (p : FinDist (Fin N))
    (draw : Fin M → Fin N) (hd : Function.Injective draw) :
    (∑ i ∈ Finset.univ.image draw, p.prob i) = ∑ a, p.prob (draw a) := by
  exact Finset.sum_image (fun _ _ _ _ h => hd h)

/-- One budget for both source estimation inequalities at any positive failure
probability, using the strict decision radius. -/
theorem utest_budget_at_failure {a ε ω budget : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hω : 0 < ω)
    (hbudget : 384 / (ω * (ε^2 * Real.sqrt a)) ≤ budget) :
    let δ := a*ε^2/8
    0 < δ ∧ 48*Real.sqrt a/(ω*δ) ≤ budget ∧
      48/(ω*Real.sqrt δ) ≤ budget := by
  dsimp only
  let δ := a*ε^2/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : δ ≤ a := by
    dsimp [δ]
    have hs : ε^2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
    nlinarith [mul_le_mul_of_nonneg_left hs ha.le]
  have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : 48*Real.sqrt a / (ω*δ) = 384/(ω * (ε^2 * Real.sqrt a)) := by
    dsimp [δ]
    field_simp [ha.ne', hε.ne', hsqrt.ne', hω.ne']
    nlinarith only [Real.sq_sqrt ha.le]
  have h2 : 48 / (ω*Real.sqrt δ) ≤ 48*Real.sqrt a / (ω*δ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hp := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδa) (Real.sqrt_nonneg δ)
    rw [← pow_two, Real.sq_sqrt hδ.le] at hp
    have hscaled := mul_le_mul_of_nonneg_left hp (show 0 ≤ 48 * ω by positivity)
    nlinarith only [hscaled]
  exact ⟨hδ, h1.le.trans hbudget, (h2.trans h1.le).trans hbudget⟩

/-- The original order in Eq. (23) suffices for the corrected strict decision radius
and failure at most one sixth in both branches of the estimator bound. -/
theorem utest_budget_suffices {a ε budget : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbudget : 2304 / (ε^2 * Real.sqrt a) ≤ budget) :
    let δ := a*ε^2/8
    0 < δ ∧ 48*Real.sqrt a/((1/6)*δ) ≤ budget ∧
      48/((1/6)*Real.sqrt δ) ≤ budget := by
  apply utest_budget_at_failure ha hε hε1 (by norm_num)
  have h : (384 : ℝ) / ((1/6) * (ε^2 * Real.sqrt a)) =
      2304 / (ε^2 * Real.sqrt a) := by ring
  simpa only [h] using hbudget


/-- The source common budget gives the required accuracy on each noncolliding
branch whose selected mass is at least the uniform baseline. -/
theorem utest_common_budget_at_mass {base a ε budget : ℝ} (L : ℕ) (hL : 0 < L)
    (hbase : 0 < base) (hmass : base ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbudget : 2304*(L : ℝ)/(ε^2*Real.sqrt base) ≤ budget) :
    let δ := a*ε^2/8
    let ω := (1 : ℝ)/(6*L)
    0 < δ ∧ 0 < ω ∧ ω ≤ 1/2 ∧
      48*Real.sqrt a/(ω*δ) ≤ budget ∧ 48/(ω*Real.sqrt δ) ≤ budget := by
  dsimp only
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have ha := hbase.trans_le hmass
  have hω : 0 < (1 : ℝ)/(6*L) := by positivity
  have hωh : (1 : ℝ)/(6*L) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 6*(L : ℝ))).mpr
    linarith
  have hbound : 384 / ((1/(6*(L : ℝ))) * (ε^2 * Real.sqrt a)) ≤ budget := by
    calc
      _ = 2304*(L : ℝ)/(ε^2*Real.sqrt a) := by
        field_simp [hLp.ne', hε.ne', (Real.sqrt_pos.mpr ha).ne']
        norm_num
      _ ≤ 2304*(L : ℝ)/(ε^2*Real.sqrt base) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass) (sq_nonneg ε))
      _ ≤ budget := hbudget
  obtain ⟨hδ, h₁, h₂⟩ := utest_budget_at_failure ha hε hε1 hω hbound
  exact ⟨hδ,hω,hωh,h₁,h₂⟩

/-- At uniform selected mass, every accurate estimate stays on the accepting
side of the strict threshold of the original uniformity test. -/
theorem utest_accept_of_estimate {base ε estimate : ℝ}
    (herror : |estimate-base| ≤ base*ε^2/8) :
    estimate ≤ (1+ε^2/8)*base := by
  nlinarith only [(abs_le.mp herror).2]


open scoped Classical

/-- The rejection probability of the measured decision branch for a fixed record.
Collisions reject immediately; other records use the prescribed strict estimate threshold. -/
noncomputable def uTestBranch {N M : ℕ} {X : Type} [Fintype X]
    (record : Fin M → Fin N) (estimate : FinDist X) (value : X → ℝ) (threshold : ℝ) : ℝ :=
  if Function.Injective record then
    ∑ x ∈ Finset.univ.filter (fun x => threshold < value x), estimate.prob x
  else 1

/-- The source branch is nonnegative for every sample record. -/
theorem utest_branch_nonneg {N M : ℕ} {X : Type} [Fintype X]
    (record : Fin M → Fin N) (estimate : FinDist X) (value : X → ℝ) (threshold : ℝ) :
    0 ≤ uTestBranch record estimate value threshold := by
  unfold uTestBranch
  split_ifs
  · exact Finset.sum_nonneg fun x _ => estimate.nonneg x
  · norm_num

/-- Each record satisfying Eq. (20) either collides and rejects immediately, or rejects
with at least the success probability of the repaired estimate. Integrating over the
actual iid record law gives the unconditional soundness bound for one test. -/
theorem utest_round_soundness {N M : ℕ} {X : Type} [Fintype X]
    (p : FinDist (Fin N)) (estimate : (Fin M → Fin N) → FinDist X) (value : X → ℝ)
    (ε base : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hbase : 0 < base)
    (hEst : ∀ r, Function.Injective r → (1+ε^2/2)*base ≤ sampleSum p r →
      (5:ℝ)/6 ≤ ∑ x ∈ Finset.univ.filter (fun x =>
        |value x-sampleSum p r| ≤ sampleSum p r * ε^2/8), (estimate r).prob x) :
    let good := fun r : Fin M → Fin N => (1+ε^2/2)*base ≤ sampleSum p r
    let threshold := (1+ε^2/8)*base
    (5:ℝ)/6 * p.probEvent good ≤
      ∑ r : Fin M → Fin N, p.probOf r * uTestBranch r (estimate r) value threshold := by
  dsimp only
  rw [FinDist.probEvent, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro r _
  have hr : 0 ≤ p.probOf r := Finset.prod_nonneg fun _ _ => p.nonneg _
  split_ifs with hgood
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hr
    unfold uTestBranch
    split_ifs with hDistinct
    · refine (hEst r hDistinct hgood).trans ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact utest_reject_of_estimate hε hε1 hbase hgood hx
      · intro x _ _
        exact (estimate r).nonneg x
    · norm_num
  · exact mul_nonneg hr (utest_branch_nonneg r (estimate r) value _)


/-- The repetition count printed in §4 implies overall rejection probability at least two
thirds when one round rejects the Eq. (19) good-record mass with confidence five sixths. -/
theorem utest_repeat_soundness (α r : ℝ) (L : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hgood : (5:ℝ)/6 * ((1:ℝ)/2 * Real.exp (-α)) ≤ r)
    (hL : 4 * Real.exp α ≤ (L:ℝ)) :
    (2:ℝ)/3 ≤ 1 - (1-r)^L := by
  have hscale : (5:ℝ)/3 ≤ r * (L:ℝ) := by
    calc
      _ = ((5:ℝ)/6 * ((1:ℝ)/2 * Real.exp (-α))) * (4 * Real.exp α) := by
        rw [show ((5:ℝ)/6 * ((1:ℝ)/2 * Real.exp (-α))) * (4 * Real.exp α) =
            (5:ℝ)/3 * (Real.exp (-α) * Real.exp α) by ring,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul hgood hL (by positivity) hr
  have hpoint : 1-r ≤ Real.exp (-r) := by
    simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-r)
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hr1) hpoint L
  rw [← Real.exp_nat_mul] at hpow
  have hstep : Real.exp ((L:ℝ) * -r) ≤ Real.exp (-(5:ℝ)/3) :=
    Real.exp_le_exp.mpr (by linarith only [hscale])
  have hlarge : (3:ℝ) ≤ Real.exp ((5:ℝ)/3) := by
    rw [show (5:ℝ)/3 = 1 + 2/3 by norm_num, Real.exp_add]
    have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have h2 : (5:ℝ)/3 ≤ Real.exp (2/3) := by
      linarith only [Real.add_one_le_exp ((2:ℝ)/3)]
    have h3 := mul_le_mul h1 h2 (by norm_num : (0:ℝ) ≤ 5/3) (Real.exp_nonneg 1)
    linarith only [h3]
  have hsmall : Real.exp (-(5:ℝ)/3) ≤ (1:ℝ)/3 := by
    rw [show -(5:ℝ)/3 = -((5:ℝ)/3) by ring, Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hlarge]
  have hfail := hpow.trans (hstep.trans hsmall)
  linarith only [hfail]


/-- Uniform samples have the same source mass statistic on every record. -/
theorem uniform_sample_sum {N M : ℕ} [NeZero N] (record : Fin M → Fin N) :
    sampleSum (uniform N) record = (M : ℝ) / (N : ℝ) := by
  simp [sampleSum, nsmul_eq_mul, div_eq_mul_inv]

/-- On uniform input the only rejection events are an initial collision or an estimate outside
the prescribed additive accuracy. The estimate law is allowed to depend on the sample record. -/
theorem utest_round_completeness {N M : ℕ} [NeZero N] {X : Type} [Fintype X]
    (estimate : (Fin M → Fin N) → FinDist X) (value : X → ℝ)
    (ε ω : ℝ) (hω : 0 ≤ ω)
    (hEst : ∀ r, Function.Injective r →
      1-ω ≤ ∑ x ∈ Finset.univ.filter (fun x =>
        |value x-(M:ℝ)/(N:ℝ)| ≤ ((M:ℝ)/(N:ℝ))*ε^2/8), (estimate r).prob x) :
    let p := uniform N
    let threshold := (1+ε^2/8)*((M:ℝ)/(N:ℝ))
    (∑ r : Fin M → Fin N, p.probOf r * uTestBranch r (estimate r) value threshold) ≤
      p.probEvent (fun r : Fin M → Fin N => ¬ Function.Injective r) + ω := by
  dsimp only
  let p := uniform N
  have hbranch (r : Fin M → Fin N) :
      uTestBranch r (estimate r) value ((1+ε^2/8)*((M:ℝ)/(N:ℝ))) ≤
      (if ¬ Function.Injective r then (1:ℝ) else 0)+ω := by
    unfold uTestBranch
    by_cases hi : Function.Injective r
    · rw [ite_eq_left hi, ite_eq_right (not_not.mpr hi), zero_add]
      let good := fun x : X => |value x-(M:ℝ)/(N:ℝ)| ≤ ((M:ℝ)/(N:ℝ))*ε^2/8
      have ht (x : X) (hx : (1+ε^2/8)*((M:ℝ)/(N:ℝ)) < value x) : ¬ good x := by
        intro h
        have hup := (abs_le.mp h).2
        nlinarith only [hup,hx]
      have h1 :
          (∑ x ∈ Finset.univ.filter (fun x => (1+ε^2/8)*((M:ℝ)/(N:ℝ)) < value x),
            (estimate r).prob x) ≤
          ∑ x ∈ Finset.univ.filter (fun x => ¬ good x), (estimate r).prob x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ht x hx
        · intro x _ _
          exact (estimate r).nonneg x
      have h2 := Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := good) (fun x => (estimate r).prob x)
      rw [(estimate r).sum_one] at h2
      exact h1.trans (by linarith [hEst r hi])
    · rw [ite_eq_right hi, ite_eq_left hi]
      linarith
  calc
    _ ≤ ∑ r : Fin M → Fin N, p.probOf r *
          ((if ¬ Function.Injective r then (1:ℝ) else 0)+ω) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left (hbranch r) (Finset.prod_nonneg fun i _ => p.nonneg _)
    _ = _ := by
      simp_rw [mul_add, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, p.sum_probOf M, one_mul]
      rfl

/-- Capping the sum of uniform-input collision errors and conditional estimation errors
at one sixth each makes the accept-all rule correct with probability at least two thirds. -/
theorem utest_repeat_completeness (r collision ω : ℝ) (L : ℕ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hbranch : r ≤ collision + ω)
    (hc : (L : ℝ)*collision ≤ 1/6) (hw : (L : ℝ)*ω ≤ 1/6) :
    (2 : ℝ)/3 ≤ (1-r)^L := by
  have hpow (k : ℕ) : 1 - (k : ℝ)*r ≤ (1-r)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (mul_nonneg hr hr)
      rw [Nat.cast_succ, pow_succ]
      calc
        _ ≤ (1 - (k : ℝ)*r) * (1-r) := by nlinarith only [h]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hr1)
  have hL : (L : ℝ)*r ≤ (L : ℝ)*collision + (L : ℝ)*ω := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hbranch (Nat.cast_nonneg L)
  linarith only [hpow L, hL, hc, hw]

end Qatlib.Papers.DistTesting09.AmpEstimation
