/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.TwoPoint
public import Qatlib.Papers.QAOACSP16.MainResults.Section.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Subadditivity of entropy on the finite cube

A scalar supporting line for x log x gives the log-sum inequality.
The choice of weights in that inequality uses only the two means.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Entropy

open PredicateFour.CSPModel

/-- Supporting line of x log x at a positive argument. -/
theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x-y ≤ phi x - x * Real.log y := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [phi,hy.le]
  have h := mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log
    (div_nonneg hx.le hy.le)) hy.le
  rw [Real.log_div hx.ne' hy.ne',mul_sub,mul_div_cancel₀ _ hy.ne',
    ← mul_assoc,mul_div_cancel₀ _ hy.ne'] at h
  unfold phi
  linarith only [h]

/-- The binary log-sum bound, allowing zero summands. -/
theorem log_sum {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    phi (x+y) ≤ phi x + phi y + -Real.log a * x + -Real.log b * y := by
  rcases (add_nonneg hx hy).eq_or_lt with hz|hz
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx',hy',phi]
  have h₁ := tangent hx (mul_pos ha hz)
  have h₂ := tangent hy (mul_pos hb hz)
  rw [Real.log_mul ha.ne' hz.ne'] at h₁
  rw [Real.log_mul hb.ne' hz.ne'] at h₂
  unfold phi at *
  linarith only [h₁,h₂,congrArg (fun t => t*(x+y)) hab]

variable {V : Type} [Fintype V] [DecidableEq V] {f g : (V → Bool) → ℝ}

/-- Jensen gap of the entropy integrand. -/
def ent (f : (V → Bool) → ℝ) := (uniformExpect fun x => phi (f x)) - phi (uniformExpect f)

/-- Monotonicity under the uniform normalization. -/
theorem mono (h : ∀ x, f x ≤ g x) : uniformExpect f ≤ uniformExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

/-- A nonnegative polynomial has positive mean unless identically zero. -/
theorem pos (hf : ∀ x, 0 ≤ f x) (hn : f ≠ fun _ => 0) : 0 < uniformExpect f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  exact div_pos (Finset.sum_pos' (fun y _ => hf y) ⟨x,Finset.mem_univ _,(hf x).lt_of_ne
    (Ne.symm hx)⟩) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Entropy of a sum is bounded by the two entropies. -/
theorem subadditive (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ent (fun x => f x + g x) ≤ ent f + ent g := by
  by_cases h₀ : f = fun _ => 0
  · simp [h₀,ent,uniformExpect_const,phi]
  by_cases h₁ : g = fun _ => 0
  · simp [h₁,ent,uniformExpect_const,phi]
  have ha := pos hf h₀
  have hb := pos hg h₁
  have hs := add_pos ha hb
  have h := mono fun x => log_sum (hf x) (hg x) (div_pos ha hs) (div_pos hb hs)
    (by rw [← add_div,div_self hs.ne'])
  rw [uniformExpect_add,uniformExpect_add,uniformExpect_add,uniformExpect_smul,
    uniformExpect_smul,Real.log_div ha.ne' hs.ne',Real.log_div hb.ne' hs.ne'] at h
  unfold ent
  rw [uniformExpect_add]
  unfold phi at *
  linarith only [h]

end Qatlib.Papers.QAOACSP16.MainResults.Entropy
