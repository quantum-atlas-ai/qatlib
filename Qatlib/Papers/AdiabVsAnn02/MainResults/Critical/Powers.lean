/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A one-sided polynomial comparison function
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

variable {m : ℕ}

/-- Second binomial coefficient in the real scalar inequalities. -/
def chooseTwo (m : ℕ) : ℝ := m*((m:ℝ)-1)/2

/-- Nonnegativity including the first two degrees. -/
theorem chooseTwo_nonneg (m : ℕ) : 0 ≤ chooseTwo m := by
  cases m with
  | zero => simp [chooseTwo]
  | succ m =>
    rw [chooseTwo,Nat.cast_succ,add_sub_cancel_right]
    positivity

/-- Retain the positive quadratic correction on the increasing side of a power. -/
theorem power_plus (hh : 1 ≤ h) (m : ℕ) :
    (h^2+m*h+chooseTwo m)*h^m ≤ h^2*(h+1)^m := by
  have hp := zero_le_one.trans hh
  induction m with
  | zero => simp [chooseTwo]
  | succ m ih =>
    rw [pow_succ h m,pow_succ (h+1),chooseTwo,Nat.cast_succ]
    have he := mul_le_mul_of_nonneg_right ih (show 0 ≤ h+1 by linarith only [hh])
    have ht := mul_nonneg (chooseTwo_nonneg m) (pow_nonneg hp m)
    unfold chooseTwo at he ht
    linarith only [he,ht]

/-- On the decreasing side the tangent bound suffices. -/
theorem power_minus (hh : 1 ≤ h) (m : ℕ) :
    (h^2-m*h)*h^m ≤ h^2*(h-1)^m := by
  have hp := zero_le_one.trans hh
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ h m,pow_succ (h-1),Nat.cast_succ]
    have he := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hh)
    linarith only [he,show 0 ≤ (m:ℝ)*h*h^m by positivity]

/-- Necessary pointwise inequality at a contact with a descending power. -/
theorem power_test (hh : 1 ≤ h) (m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (-z)*h^m ≤ a*(h^m-(h+1)^m)+b*(h^m-(h-1)^m)) :
    a*chooseTwo m ≤ z*h^2+(b-a)*m*h := by
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le hh) m)
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg h),
    mul_le_mul_of_nonneg_left (power_plus hh m) ha,
    mul_le_mul_of_nonneg_left (power_minus hh m) hb]

/-- Any fixed comparison constant can be overcome by taking a fixed,
sufficiently large polynomial degree. -/
theorem power_degree (h : ℝ) : ∃ m : ℕ, 0 < m ∧ h+h*m < chooseTwo m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4*|h|+3)
  have hh : 3 < (m:ℝ) := by linarith only [hm,abs_nonneg h]
  have hp : 0 < (m:ℝ) := by linarith only [hh]
  refine ⟨m,by exact_mod_cast hp,?_⟩
  have hx : 4*h+3 < (m:ℝ) := by linarith only [hm,le_abs_self h]
  unfold chooseTwo
  linarith only [hx,sq_nonneg (m:ℝ),mul_lt_mul_of_pos_right hx hp]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
