/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Triangle
public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.TwoPoint
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Lift the two-point estimate to the normalized cube
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

variable {l : ℕ}

variable {α : Type} [Fintype α] {X Y : ℝ} {f g : α → ℝ}

/-- The cost of removing one binary coordinate at order 2l. -/
def weight (l : ℕ) : ℝ := (2*l-1:ℕ)

/-- Even for functions depending on arbitrarily many other bits, a fresh
sign incurs one factor of 2l−1 on the square of the second branch. -/
theorem branch (hl : 0 < l) (e : Equiv.Perm α) (s : α → ℝ)
    (hs : ∀ x, s x ^ 2 = 1) (he : ∀ x, s (e x) = -s x)
    (hf : ∀ x, f (e x) = f x) (hg : ∀ x, g (e x) = g x)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : (𝔼 x, (f x)^(2*l)) ≤ X^l) (hb : (𝔼 x, (g x)^(2*l)) ≤ Y^l) :
    (𝔼 x, (f x + s x * g x)^(2*l)) ≤ (X + weight l * Y)^l := by
  let h := fun x => (f x + s x * g x)^(2*l)
  have hw : 0 ≤ weight l := Nat.cast_nonneg _
  have hp (x : α) :
      (h x + h (e x))/2 ≤ (f x ^ 2 + weight l * g x ^ 2)^l := by
    unfold h
    rw [he,hf,hg,neg_mul,← sub_eq_add_neg]
    have h' := two_point l (f x) (s x*g x)
    rw [mul_pow,hs,one_mul] at h'
    exact h'
  have hv : (𝔼 x, h (e x)) = 𝔼 x, h x :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  have ht : (𝔼 x, h x) = (𝔼 x, (h x + h (e x))/2) := by
    rw [← Finset.expect_div,Finset.expect_add_distrib,hv]
    ring
  refine ht.trans_le ((Finset.expect_le_expect (fun x _ => hp x)).trans ?_)
  apply triangle (f := fun x => f x ^ 2) (g := fun x => weight l * g x ^ 2)
    hl hx (mul_nonneg hw hy) (fun _ => sq_nonneg _) (fun _ => mul_nonneg hw (sq_nonneg _))
  · simpa only [pow_mul] using ha
  · simp_rw [mul_pow,← pow_mul,← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hw _)

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
