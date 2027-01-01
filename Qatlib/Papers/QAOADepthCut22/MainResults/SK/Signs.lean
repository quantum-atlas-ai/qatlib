/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Bar
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signs and the triangular SK interaction

A nonzero paired contribution to an update at level t requires a
strictly lower level. This provides an explicit ordering by level
without an assumption about the existence of a topological order.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


variable (β γ : Fin p → ℝ) (m : ℕ)

theorem R_symmetric {u : Edges p} (h : level u = 0) :
    R β γ m u = Q β u := by rw [R,(lemma_seven β γ m u).1 h,mul_one]

theorem Q_bar {u : Edges p} (h : level u ≠ 0) : Q β (bar u) = -Q β u := by
  have ht : ¬ InB0 (path u) := fun he => h ((symmetric_iff _).mpr he)
  have he := prime_weight β ht
  rw [factor_hat,factor_path,← mul_neg] at he
  exact mul_left_cancel₀ (show (1/2:ℂ) ≠ 0 by norm_num) he

theorem R_bar {u : Edges p} (h : level u ≠ 0) : R β γ m (bar u) = -R β γ m u := by
  rw [R,R,Q_bar β h,(lemma_seven β γ m u).2,neg_mul]

/-- Eq. (6.22), with v the source and u the destination. -/
def delta (v u : Edges p) :=
  (1/2:ℂ) * ((phase γ u (bar v) : ℂ)^2 - (phase γ u v : ℂ)^2)

theorem delta_bar (v u : Edges p) : delta γ (bar v) u = -delta γ v u := by
  rw [delta,delta,bar_twice]
  ring

theorem delta_zero {u v : Edges p} (h : level u ≤ level v) : delta γ v u = 0 := by
  rw [delta,phase_eq,phase_eq,path_bar,dot_prime_right γ h,Complex.ofReal_neg,neg_sq,
    sub_self,mul_zero]

/-- The part of the exponential involving only symmetric words. -/
def X (u : Edges p) :=
  Q β u * Complex.exp (-(1/2:ℂ) *
    ∑ v with level v = 0, Q β v * (phase γ u v : ℂ)^2)

theorem X_symmetric {u : Edges p} (h : level u = 0) : X β γ u = Q β u := by
  have he : ∑ v with level v = 0, Q β v * (phase γ u v : ℂ)^2 = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    have hu := (symmetric_iff (path u)).mp h
    have hv' := (symmetric_iff (path v)).mp (Finset.mem_filter.mp hv).2
    simp only [phase_eq,dot_zero γ hu hv',Complex.ofReal_zero,
      sq,mul_zero]
  rw [X,he,mul_zero,Complex.exp_zero,mul_one]

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
