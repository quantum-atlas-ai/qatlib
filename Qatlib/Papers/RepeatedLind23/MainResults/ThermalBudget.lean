/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalLimit

@[expose] public section

/-!
# An integer prescription for the accuracy and map count

The full and truncated schedules use different constants. In particular,
the truncation is allowed to grow in norm. The extra threshold keeps its
accumulated growth bounded by `exp 1`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D m : ℕ}

/-- Positive integer schedule for a finite-step error constant. -/
def rounds (t C ε : ℝ) : ℕ := ⌈max t (t ^ 2 * C / ε)⌉₊

theorem rounds_spec {t ε C : ℝ} (ht : 0 < t) (he : 0 < ε) :
    0 < rounds t C ε ∧ t / rounds t C ε ≤ 1 ∧
    t ^ 2 / rounds t C ε * C ≤ ε ∧ (rounds t C ε : ℝ) < max t (t ^ 2 * C / ε) + 1 := by
  have hb : max t (t ^ 2 * C / ε) ≤ (rounds t C ε : ℝ) := Nat.le_ceil _
  have h := (le_max_left _ _).trans hb
  have hn : (0 : ℝ) < rounds t C ε := ht.trans_le h
  refine ⟨by exact_mod_cast hn, (div_le_one hn).2 h, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hn, mul_comm ε]
    exact (div_le_iff₀ he).mp ((le_max_right _ _).trans hb)
  · exact Nat.ceil_lt_add_one (ht.le.trans (le_max_left _ _))

/-- Thermal counterpart of Corollary 2.1, including integer rounding. -/
theorem schedule {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    (hm : 0 < m) (h : Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let C := cost hm G V ω
    let n := rounds t C ε
    0 < n ∧ correspondenceError G (baths G.ham V ω t n) (fun i => state (p i)) t n ≤ ε ∧
    (n : ℝ) < max t (t ^ 2 * C / ε) + 1 ∧
    ((m * n : ℕ) : ℝ) < m * (max t (t ^ 2 * C / ε) + 1) := by
  obtain ⟨hn, hs, hc, hn'⟩ := rounds_spec (C := cost hm G V ω) ht he
  refine ⟨hn, (limiting_bounds hm h hp ω hn ht hs).1.trans hc, hn', ?_⟩
  rw [Nat.cast_mul]
  exact mul_lt_mul_of_pos_left hn' (by positivity)

/-- Truncation bound with a constant independent of the step count. -/
theorem truncated_schedule {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    (hm : 0 < m) (h : Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (hs : t / n ≤ 1)
    (hg : t ^ 2 * (m * maxTail hm G.ham V ω) ≤ n) :
    secondError G (baths G.ham V ω t n) (fun i => state (p i)) t n ≤
      Real.exp 1 * (t ^ 2 / n * coefficient G m (maxRate hm G.ham V) (bend m G.ham)) := by
  refine (limiting_bounds hm h hp ω hn ht hs).2.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [Real.exp_le_exp, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact hg
  · have hb := coefficient_nonneg G m (maxRate_nonneg hm G.ham V)
      (show 0 ≤ bend m G.ham by unfold bend; positivity)
    positivity

/-- For one thermal collision per pass this gives Eq. (28), with an explicit
factor `2 exp 1` for all sufficiently large step counts. -/
theorem single_second {G : GKSL D} {V : Fin 1 → Operator D} {p : Fin 1 → ℝ}
    (h : Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin 1 → ℝ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (hs : t / n ≤ 1)
    (hg : t ^ 2 * maxTail (by decide) G.ham V ω ≤ n) :
    secondError G (baths G.ham V ω t n) (fun i => state (p i)) t n ≤
      2 * Real.exp 1 * secondBudget G.ham G 1 n t := by
  refine (truncated_schedule (by decide) h hp ω hn ht hs (by simpa using hg)).trans ?_
  simp only [secondBudget, coefficient, bend, passCost, Nat.cast_one, one_mul, div_one,
    sub_self, mul_zero, zero_div, zero_mul, add_zero]
  have hc : 0 ≤ Real.exp 1 * (t ^ 2 / n) * lindbladOneNorm G ^ 2 := by positivity
  field_simp at hc ⊢
  nlinarith [mul_nonneg (Real.exp_pos 1).le
    (mul_nonneg (sq_nonneg t) (sq_nonneg (lindbladOneNorm G)))]

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
