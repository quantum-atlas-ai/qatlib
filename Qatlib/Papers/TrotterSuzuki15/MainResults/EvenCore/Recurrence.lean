/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Convergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real power coefficients for the shifted even-potential equation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}


/-- The homogeneous equation is y″ = (1+x^(2d)) y.
These are its real power coefficients at prescribed initial
data a,b, defined prior to proving convergence. -/
def terms (d : ℕ) (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | n+2 =>
      (terms d a b n + if 2*d ≤ n then terms d a b (n-2*d) else 0) /
      (((n:ℝ)+1)*((n:ℝ)+2))
termination_by n => n
decreasing_by all_goals omega

/-- Zero extension of coefficients shifted up by 2d places. -/
def shifted (d : ℕ) (u : ℕ → ℝ) (n : ℕ) :=
  if 2*d ≤ n then u (n-2*d) else 0

variable {a b : ℝ}

/-- The recurrence with the polynomial shift made explicit. -/
theorem step (d : ℕ) (a b : ℝ) (n : ℕ) :
    terms d a b (n+2) = (terms d a b n + shifted d (terms d a b) n) /
      (((n:ℝ)+1)*((n:ℝ)+2)) := by rw [terms,shifted]

/-- The algebraic recurrence is precisely the second-order
equation at each coefficient. -/
theorem twice (d : ℕ) (a b : ℝ) (n : ℕ) :
    differentiated (differentiated (terms d a b)) n =
      terms d a b n + shifted d (terms d a b) n := by
  rw [differentiated,differentiated,step,Nat.cast_add,Nat.cast_one,
    show (n:ℝ)+1+1 = n+2 by ring,← mul_assoc,mul_div_cancel₀ _ (by positivity)]

/-- Nonnegative initial data give nonnegative coefficients. -/
theorem terms_nonnegative (d : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ terms d a b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [terms]; exact ha
    | 1 => rw [terms]; exact hb
    | n+2 =>
      rw [step,shifted]
      exact div_nonneg (add_nonneg (ih n (by omega))
        (by split; exact ih _ (by omega);exact le_rfl)) (by positivity)

/-- Strictly positive coefficients persist in their parity. -/
theorem terms_positive (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < terms d a b n) :
    0 < terms d a b (n+2) := by
  rw [step,shifted]
  refine div_pos (add_pos_of_pos_of_nonneg h ?_) (by positivity)
  split
  · exact terms_nonnegative d ha hb _
  exact le_rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
