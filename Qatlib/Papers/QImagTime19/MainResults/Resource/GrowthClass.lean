/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Growth classes of the global QITE resource bound

In one dimension the envelope in Equation (36) is polynomial at
fixed local parameters. For dimensions at least two with a positive
coefficient, this particular envelope exceeds every polynomial. The
latter comparison is about an upper bound and gives no lower bound
on algorithms or even on the gate count of an individual circuit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.GrowthClass

open Filter Asymptotics GlobalCost

/-- The one-dimensional bound has a concrete integer polynomial degree. -/
theorem line (a : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    curve a 1 L ≤ Real.exp a * (L : ℝ) ^ (⌈a⌉₊ + 1) := by
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hp : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one hl
  have h := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Real.log_nonneg hl))
  rw [Real.exp_nat_mul, Real.exp_log hp] at h
  rw [curve, pow_one, mul_add, mul_one, Real.exp_add, pow_succ, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos a).le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h hp.le

/-- Big O for variable register size and any splitting L = n m into
positive numbers of rounds and local terms. -/
theorem quasi (N n m : ℕ → ℕ) (k d : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i) :
    (fun i => (volume (n i * m i) (sites (N i) k d (n i) (m i) C ε) : ℝ))
      =O[atTop] (fun i => curve (exponent C ε k d) d (n i * m i)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨770,Filter.Eventually.of_forall fun i => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by unfold curve; positivity)]
  exact global_bound _ k d hC hε (hn i) (hm i)

/-- Polynomial bound for dimension one with exactly the same table,
sweep and native execution counts. -/
theorem polynomial (N n m : ℕ → ℕ) (k : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i) :
    (fun i => (volume (n i * m i) (sites (N i) k 1 (n i) (m i) C ε) : ℝ))
      =O[atTop] (fun i => (↑(n i * m i : ℕ) : ℝ) ^ (⌈exponent C ε k 1⌉₊ + 1)) := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨770 * Real.exp (exponent C ε k 1),Filter.Eventually.of_forall fun i => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), mul_assoc]
  exact (global_bound _ k 1 hC hε (hn i) (hm i)).trans
    (mul_le_mul_of_nonneg_left (line _ (Nat.mul_pos (hn i) (hm i))) (by norm_num))

/-- In dimension two or higher, the envelope eventually beats every
fixed multiple of any given power. This concerns only the curve. -/
theorem dominates {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 2 ≤ d) (c : ℝ) (p : ℕ) :
    ∀ᶠ L : ℕ in atTop, c * (L : ℝ)^p < curve a d L := by
  let b := max c 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((b + p) / a))] with L hL hx hy
  let x := Real.log L
  change 1 ≤ x at hx
  change (b + p) / a ≤ x at hy
  have hx' : 0 ≤ x := by linarith
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have ht' : Real.log b + (p : ℝ) * x < a * (1+x)^d := by
    have hmul := (div_le_iff₀ ha).mp hy
    calc
      _ < (b + (p : ℝ)) * x := by
        linarith [Real.log_le_sub_one_of_pos hb, mul_le_mul_of_nonneg_left hx hb.le]
      _ ≤ a * x^2 := by nlinarith [mul_le_mul_of_nonneg_right hmul hx']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hx' (by linarith : x ≤ 1+x) 2).trans
          (pow_le_pow_right₀ (by linarith) hd)) ha.le
  have h := Real.exp_lt_exp.mpr ht'
  unfold x at h
  rw [Real.exp_add, Real.exp_log hb, Real.exp_nat_mul, Real.exp_log (by linarith)] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (h.trans_le (le_mul_of_one_le_left (Real.exp_pos _).le hL'))

/-- A polynomial runtime claim in higher dimension needs an additional
argument beyond the quasi-polynomial envelope. -/
theorem no_polynomial_envelope {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 2 ≤ d) (p : ℕ) :
    ¬ curve a d =O[atTop] (fun L : ℕ => (L : ℝ) ^ p) := by
  intro h
  obtain ⟨c,hc⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨L,hL,hg⟩ := (hc.and (dominates ha hd c p)).exists
  rw [Real.norm_of_nonneg (by unfold curve; positivity), Real.norm_of_nonneg (by positivity)] at hL
  exact hg.not_ge hL

end Qatlib.Papers.QImagTime19.MainResults.Resource.GrowthClass
