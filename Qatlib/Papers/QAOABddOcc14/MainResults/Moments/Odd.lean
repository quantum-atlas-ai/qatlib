/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Pass from even moments to the odd order needed for the sine remainder
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

open Incidence Readout

variable {n l D : ℕ} {T : Finset (Triple n)} {p q : Triple n} {A : E3Instance n}

/-- Integer-power Young inequality with one unit of exponent difference. -/
theorem interpolate (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (m : ℕ) :
    ((m:ℝ)+1)*x^m*t ≤ t^(m+1) + m*x^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih ht
    have hs : 0 ≤ ((m:ℝ)+1)*x^m*(x-t)^2 := by positivity
    simp only [pow_succ] at h ⊢
    linarith only [h,hs]

/-- For a uniform finite distribution, a scale bounding the next
absolute moment also bounds this one. -/
theorem descend {α : Type} [Fintype α] [Nonempty α] (x : α → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t)
    (h : (𝔼 i, |x i|^(m+1)) ≤ t^(m+1)) :
    (𝔼 i, |x i|^m) ≤ t^m := by
  have h₁ := Finset.expect_le_expect (s := Finset.univ)
    (fun i _ => interpolate |x i| t (abs_nonneg _) ht.le m)
  rw [← Finset.expect_mul,← Finset.mul_expect,Finset.expect_add_distrib,
    Fintype.expect_const,← Finset.mul_expect] at h₁
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((m:ℝ)+1)*t)
  have h₂ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)
  rw [pow_succ t] at h₁ h₂
  linarith only [h₁,h₂]

/-- Bound the odd absolute moment of order r by (r times the radius) to power r.
This form suffices for the factorial cancellation in (34). -/
theorem odd_bound (hp : p ∈ presentTriples A) (hb : A.BoundedOccurrence D)
    {r : ℕ} (hr : Odd r) :
    (𝔼 x : Basis n, |changeAt A p x|^r) ≤ ((r:ℝ) * radius D)^r := by
  obtain ⟨k,rfl⟩ := hr
  apply descend _ _ (mul_pos (by positivity) (radius_pos _))
  have he (x : Basis n) :
      |changeAt A p x|^(2*k+1+1) = changeAt A p x ^ (2*(k+1)) := by
    rw [show 2*k+1+1 = 2*(k+1) by omega,(even_two_mul (k+1)).pow_abs]
  simp_rw [he]
  have hw : weight (k+1) = ((2*k+1:ℕ):ℝ) := by
    rw [weight,show 2*(k+1)-1=2*k+1 by omega]
  have h := even_bound hp hb (show 0 < k+1 by omega)
  rw [hw] at h
  exact h

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
