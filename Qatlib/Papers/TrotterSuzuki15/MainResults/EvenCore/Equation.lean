/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Radius
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Differentiation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entire solutions of the shifted even-potential equation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}


variable {a b : ℝ}

/-- A shift by 2d places in the coefficients multiplies the
whole function by the corresponding coordinate power. -/
theorem shifted_sum {u : ℕ → ℝ} (h : Coefficients u) (d : ℕ) (x : ℝ) :
    Summable (fun n => shifted d u n*x^n) ∧ value (shifted d u) x = x^(2*d)*value u x := by
  have he (n : ℕ) : shifted d u (n+2*d)*x^(n+2*d) = x^(2*d)*(u n*x^n) := by
    rw [shifted,ite_eq_left (by omega),Nat.add_sub_cancel,pow_add]
    ring
  have hs : Summable (fun n => shifted d u n*x^n) := by
    rw [← summable_nat_add_iff (2*d)]
    simp only [he]
    exact (h.converges x).mul_left _
  have hz : ∑ n ∈ Finset.range (2*d), shifted d u n*x^n = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [shifted,ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)),zero_mul]
  refine ⟨hs,?_⟩
  unfold value
  rw [← hs.sum_add_tsum_nat_add (2*d),hz,zero_add]
  simp only [he,tsum_mul_left]

/-- The nonnegative shifted even potential 1+x^(2d). -/
def potential (d : ℕ) (x : ℝ) := 1+x^(2*d)

/-- The two-parameter solution with initial value a and
initial derivative b. -/
def solution (d : ℕ) (a b : ℝ) := value (terms d a b)

/-- Smoothness at every real point. -/
theorem smooth_solution (d : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContDiff ℝ ∞ (solution d a b) := (entire d ha hb).smooth

/-- The chosen data are realized exactly at zero. -/
theorem initial (d : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    solution d a b 0 = a ∧ deriv (solution d a b) 0 = b := by
  have h := entire d ha hb
  rw [solution,h.origin,h.deriv_eq,h.derivative.origin,differentiated]
  simp [terms]

/-- The second derivative equals multiplication by the shifted
even potential. -/
theorem equation (d : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    deriv (deriv (solution d a b)) x = potential d x * solution d a b x := by
  have h := entire d ha hb
  obtain ⟨hs,hv⟩ := shifted_sum h d x
  rw [solution,h.deriv_eq,h.derivative.deriv_eq,potential,add_mul,one_mul,← hv]
  unfold value
  simp only [twice,add_mul]
  exact (h.converges x).tsum_add hs

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
