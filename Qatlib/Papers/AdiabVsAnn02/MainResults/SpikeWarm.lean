/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ProductStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The hot part of the spike schedule

For the linear reference process, each unconditioned marginal stays
away from the barrier fraction 1/4 during the hot part of any cooling
schedule. Independence gives a bound for the complete tail.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike

open Finset

variable {n m : ℕ}

/-- Invariant for the reference law before a possible visit to the
spike. A future unit-uphill rate also bounds the current bit bias. -/
def Warm (p : Fin n → ℝ) (l : List (Choice (Fin n))) : Prop :=
  ∀ i, 3/8 ≤ p i ∧ p i ≤ 1/2 ∧ ∀ c ∈ l, c.bath.rate / 2 ≤ p i

/-- The initial uniform law meets the invariant for any schedule. -/
theorem fair_warm (l : List (Choice (Fin n))) : Warm (fair n) l := by
  intro i
  refine ⟨by norm_num [fair],le_rfl,?_⟩
  intro c _
  exact div_le_div_of_nonneg_right c.bath.rate_bounds.2 (by norm_num)

/-- The invariant implies the usual bounds on each bit probability. -/
theorem Warm.valid {p : Fin n → ℝ} {l : List (Choice (Fin n))} (h : Warm p l) (i : Fin n) :
    p i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_trans (by norm_num) (h i).1,le_trans (h i).2.1 (by norm_num)⟩

/-- A hot proposal updates the selected marginal and preserves the
invariant for all later steps, regardless of the chosen sites. -/
theorem warm_next {p : Fin n → ℝ} {c : Choice (Fin n)} {l : List (Choice (Fin n))}
    (hp : Warm p (c::l)) (hc : Cooling (c::l)) (hx : 3/4 ≤ c.bath.rate) :
    Warm (update c p) l := by
  have ho := (List.pairwise_cons.mp hc).1
  intro i
  by_cases h : i = c.site
  · subst i
    rw [update,Function.update_self]
    have h₁ := (hp c.site).2.1
    have h₂ := (hp c.site).2.2 c (List.mem_cons_self ..)
    have h₃ := c.bath.rate_bounds.1
    have ha : c.bath.rate / 2 ≤ c.bath.rate * (1-p c.site) := by
      nlinarith [mul_le_mul_of_nonneg_left h₁ h₃]
    refine ⟨by linarith,?_,fun d hd => ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h₂ h₃,sq_nonneg (1-c.bath.rate)]
    · linarith [show d.bath.rate ≤ c.bath.rate from ho _ hd]
  · rw [update,Function.update_of_ne h]
    exact ⟨(hp i).1,(hp i).2.1,fun d hd => (hp i).2.2 d (List.mem_cons_of_mem _ hd)⟩

/-- Exponential rate for visits to the lower tail of the reference law. -/
def decay : ℝ := 28561/32768

/-- A positive test covering the spike and the layer immediately above it. -/
def test (m : ℕ) (z : Bits (4*m)) : ℝ := 2^(m+1) * (1/2:ℝ)^hammingWeight z

/-- The test also bounds zero away from the rare event. -/
theorem test_nonneg (z : Bits (4*m)) : 0 ≤ test m z := by unfold test; positivity

/-- Markov's test dominates one on every weight up to m+1. -/
theorem test_covers {z : Bits (4*m)} (hz : hammingWeight z ≤ m+1) : 1 ≤ test m z := by
  have h : (1/2:ℝ)^(m+1) ≤ (1/2:ℝ)^hammingWeight z :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hz
  exact le_trans (by rw [← mul_pow]; norm_num)
    (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(m+1)))

/-- At most twice an exponentially decaying term bounds the full
expectation. The calculation uses the law of all 4m bits together. -/
theorem warm_tail {p : Fin (4*m) → ℝ} {l : List (Choice (Fin (4*m)))} (hp : Warm p l) :
    avg p (test m) ≤ 2 * decay^m := by
  unfold test
  rw [avg_scale,generating]
  have h : (∏ i, (p i*(1/2)+(1-p i))) ≤ ∏ _ : Fin (4*m), (13/16:ℝ) := by
    refine prod_le_prod₀ ?_ ?_
    · intro i _
      linarith [(hp i).2.1]
    · intro i _
      linarith [(hp i).1]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(m+1))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,pow_mul,pow_succ (2:ℝ) m]
  calc
    _ = 2 * (2^m * ((13/16:ℝ)^4)^m) := by ring
    _ = _ := by rw [← mul_pow]; norm_num [decay]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike
