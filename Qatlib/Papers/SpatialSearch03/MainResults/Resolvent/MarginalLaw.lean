/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Marginal
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.UnitAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The marginal dimension with the paper's exact logarithmic clock

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


/-- The leading constant in the second moment at dimension four. -/
def marginalMoment (n : ℕ) := Real.log ((n:ℝ)^4) / (32 * Real.pi^2)

/-- The error in (43) is negligible relative to the actual lattice sum. -/
theorem leading_four : Leading 4 marginalMoment := by
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt
    (Real.exp (marginalBudget 4 2 / ε * logFactor))
  refine ⟨max 80 m,?_⟩
  intro n hn inst
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hl := (Real.lt_log_iff_exp_lt (by linarith : 0 < (n:ℝ))).mpr
    (hm.trans_le (Nat.cast_le.mpr (show m ≤ n by omega)))
  have hs := hl.le.trans ((div_le_iff₀ logFactor_pos).mp (log_le_latSum2 n))
  have hc := (div_le_iff₀ he).mp (le_of_mul_le_mul_right hs logFactor_pos)
  refine ⟨?_,?_⟩
  · unfold marginalMoment
    rw [Real.log_pow]
    have := Real.log_pos h1
    positivity
  · rw [abs_sub_comm]
    exact (fourth_second_log (by omega : 80 ≤ n)).trans (by linarith)

/-- The two ordered roots, both derivatives and the actual oscillation
at the continuum coupling in (97)–(99), with uniform scaled-time control. -/
theorem fourth_critical_law {η : ℝ} (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], CriticalLaw n 4 (marginalMoment n) η :=
  leading_four.law le_rfl he

/-- At the specific time in the paper, the normalized amplitude converges
to sin 1. The estimate works for every marked site simultaneously. -/
theorem fourth_unit_angle {η : ℝ} (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ w : V n 4,
      |‖signal (continuum 4) w (Real.sqrt ((n:ℝ)^4 * marginalMoment n) / continuum 4)‖ /
        (continuum 4 / Real.sqrt (marginalMoment n)) - Real.sin 1| ≤ η :=
  leading_four.unit_angle le_rfl he

/-- Explicit nonvanishing coefficient of the logarithmic success probability. -/
theorem fourth_probability :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ w : V n 4,
      8 * Real.pi^2 * (Real.sin 1)^2 * (continuum 4)^2 ≤
        Real.log ((n:ℝ)^4) *
          success (continuum 4) w (Real.sqrt ((n:ℝ)^4 * marginalMoment n) / continuum 4) := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  obtain ⟨m,hm⟩ := fourth_critical_law (show 0 < Real.sin 1 / 4 by positivity)
  refine ⟨m,?_⟩
  intro n hn inst w
  have h := (hm n hn).probability (by linarith) w
  unfold marginalMoment at h ⊢
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
