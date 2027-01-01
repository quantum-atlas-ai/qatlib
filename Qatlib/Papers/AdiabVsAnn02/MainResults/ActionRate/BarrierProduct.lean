/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.EndpointComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A two-sided comparison on every edge separating the chosen endpoints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

variable {f : ℕ → ℝ} {δ : ℝ}

private theorem exp_diff (a b : ℝ) (h : δ ≤ a-b) :
    (1-exp (-δ))*exp a ≤ exp a-exp b := by
  have ht : exp b ≤ exp (-δ)*exp a := by
    rw [← exp_add,exp_le_exp]
    linarith only [h]
  linarith only [ht]

/-- The two propagation costs multiply to a single action difference, up to
a size-independent loss at the cut. -/
theorem Mode.product (h : Mode q n s x) (hj : j ≤ n) (hik : i ≤ k) (hkj : k < j)
    (ht : ∀ m, i ≤ m ∧ m ≤ j → LowerTest q n s x f m)
    (hf : ∀ l m, i ≤ l → l ≤ m → m ≤ j → f l ≤ f m)
    (hδ : 0 < δ) (hd : δ ≤ f (k+1)-f k) :
    (1-exp (-δ))^2*(x i*x j) ≤ exp (f j-f i)*(x k*x (k+1)) := by
  have h₁ := h.from_left (hkj.trans_le hj)
    (fun m hl hr => ht m ⟨hl.le,by omega⟩) (fun m hl hr => hf m (k+1) hl hr hkj)
    hik (Nat.le_succ k)
  have h₂ := h.from_right hj (fun m hl hr => ht m ⟨by omega,hr.le⟩)
    (fun m hl hr => hf k m hik hl hr) (Nat.le_succ k) hkj
  have hi := h.pos (by omega : i ≤ n)
  have hv := h.pos hj
  have hc : 0 < 1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  have h₃ : x i*((1-exp (-δ))*exp (f i-f k)) ≤ x k :=
    (mul_le_mul_of_nonneg_left (exp_diff _ _ (by linarith only [hd])) hi.le).trans h₁
  have h₄ : x j*((1-exp (-δ))*exp (f (k+1)-f j)) ≤ x (k+1) :=
    (mul_le_mul_of_nonneg_left (exp_diff _ _ (by linarith only [hd])) hv.le).trans h₂
  have h₅ : exp (f i-f j) ≤ exp (f i-f k)*exp (f (k+1)-f j) := by
    rw [← exp_add,exp_le_exp]
    linarith only [hd,hδ]
  apply le_of_mul_le_mul_left _ (exp_pos (f i-f j))
  rw [← mul_assoc (exp _) (exp _),← exp_add,show f i-f j+(f j-f i)=0 by ring,
    exp_zero,one_mul]
  refine (mul_le_mul_of_nonneg_right h₅ (by positivity :
    0 ≤ (1-exp (-δ))^2*(x i*x j))).trans ?_
  apply le_trans _ (mul_le_mul h₃ h₄ (by positivity) (h.pos (by omega : k ≤ n)).le)
  exact le_of_eq (by ring)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
