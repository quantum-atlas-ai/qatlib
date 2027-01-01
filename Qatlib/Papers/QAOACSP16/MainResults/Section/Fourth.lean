/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The degree-dependent fourth moment inequality

Starting from a constant, the two-point recursion costs a factor
of nine per degree. The number of ambient variables is arbitrary.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Bonami

open PredicateFour.CSPModel PredicateFour.Typicality

variable {V : Type} [Fintype V] [DecidableEq V]
variable {f g : (V → Bool) → ℝ} {k : ℕ}

/-- Bound the mixed product at the adjacent induction levels. -/
theorem mixed (hf : moment f 4 ≤ 9^(k+1) * moment f 2 ^ 2)
    (hg : moment g 4 ≤ 9^k * moment g 2 ^ 2) :
    uniformExpect (fun x => f x ^ 2 * g x ^ 2) ≤ 3 * 9^k * moment f 2 * moment g 2 := by
  have he (h : (V → Bool) → ℝ) : moment (fun x => h x ^ 2) 2 = moment h 4 := by
    simp only [moment,← pow_mul]
  have h := cauchy (fun x => f x ^ 2) (fun x => g x ^ 2)
  rw [he,he] at h
  have hu := h.trans (mul_le_mul hf hg (fourth_nonneg _) (by positivity))
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by positivity) (second_nonneg f))
    (second_nonneg g))
  exact hu.trans_eq (by rw [pow_succ]; ring)

/-- With no nonconstant character the fourth moment bound is immediate. -/
theorem order_zero (h : ∀ T, Walsh.coeff f T ≠ 0 → T = ∅) (k : ℕ) :
    moment f 4 ≤ 9^k * moment f 2 ^ 2 := by
  have he (x : V → Bool) : f x = Walsh.coeff f ∅ := by
    rw [← Walsh.inversion f x,Finset.sum_eq_single ∅]
    · simp [charFun]
    · intro T _ ht
      rw [show Walsh.coeff f T = 0 by exact not_not.mp (mt (h T) ht),zero_mul]
    · simp
  simp only [moment,he,uniformExpect_const,← pow_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- Fourth moment estimate, keeping track of all remaining variables. -/
theorem on_set (S : Finset V) (hf : Within f S k) :
    moment f 4 ≤ 9^k * moment f 2 ^ 2 := by
  induction S using Finset.induction_on generalizing f k with
  | empty =>
    exact order_zero (fun T h => Finset.subset_empty.mp (hf T h).1) k
  | @insert j S _ ih =>
    cases k with
    | zero =>
      exact order_zero (fun T h =>
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hf T h).2)) 0
    | succ k =>
      obtain ⟨h₁,h₂⟩ := split j f hf
      have he := ih h₁
      have ho := ih h₂
      have hm := mixed he ho
      rw [four j f,two j f,pow_succ]
      rw [pow_succ] at he
      linarith only [he,ho,hm,show 0 ≤ 9^k * moment (oddPart j f) 2 ^ 2 by positivity]

/-- Fourth moment for any real polynomial of Fourier degree at most k. -/
theorem fourth (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) :
    moment f 4 ≤ 9^k * moment f 2 ^ 2 :=
  on_set Finset.univ (fun T ht => ⟨Finset.subset_univ T,le_of_not_gt (mt (hf T) ht)⟩)

end Qatlib.Papers.QAOACSP16.MainResults.Bonami
