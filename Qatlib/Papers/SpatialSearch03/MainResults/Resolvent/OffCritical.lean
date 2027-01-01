/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Response
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Paid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform classical-order success away from the continuum critical value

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


variable {γ δ : ℝ} {w i : V n d} {r : ℕ}

variable {a : ℝ}

/-- An explicit constant covering unbounded couplings as well as small ones. -/
def offFactor (d : ℕ) (a : ℝ) :=
  max 4 (((2 * infraredFactor d + 4) * (2 * ((3^(d+1) + 1) / 16) + 1)) / (a/2))

theorem off_bound (hd : 3 ≤ d) (hn : d+1 < n) (ha : 0 < a)
    (hs : 6 * budget d ≤ a * n) (hg : 0 < γ) (h : a ≤ |γ - continuum d|)
    (w : V n d) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^d) ≤ offFactor d a := by
  have : NeZero d := ⟨by omega⟩
  rcases le_or_gt (2 * latSum1 n d) γ with hh|hh
  · exact (high_coupling γ w hg hh t).trans (le_max_left _ _)
  have hr := fixed_distance hd hn hs h
  have h1 := response hd hg w t
  apply le_max_of_le_right
  rw [le_div_iff₀ (by positivity)]
  refine ((mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤
    ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^d))).trans h1).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [latSum1_le (NeZero.pos n) hd])
    (by linarith [infraredFactor_nonneg d])

/-- For d≥3, a fixed offset from the continuum resonance forces success between
1/N and C/N at every time. The bound is uniform over all positive rates. -/
theorem off_critical (d : ℕ) (hd : 3 ≤ d) (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ, 0 < γ → a ≤ |γ - continuum d| →
      ∀ (w : V n d) (t : ℝ),
        1 ≤ (n:ℝ)^d * success γ w t ∧ (n:ℝ)^d * success γ w t ≤ offFactor d a ^ 2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (6 * budget d / a)
  refine ⟨max (d+2) m,?_⟩
  intro n hn inst γ hg he w t
  have hs := (div_le_iff₀ ha).mp (hm.le.trans (Nat.cast_le.mpr (show m ≤ n by omega)))
  rw [mul_comm (n:ℝ)] at hs
  have hu := off_bound hd (by omega) ha hs hg he w t
  have hl := mul_le_mul_of_nonneg_right (signal_floor γ w hg t) (scale_pos n d).le
  rw [inv_mul_cancel₀ (scale_pos n d).ne'] at hl
  have hp := zero_le_one.trans hl
  have hx : (n:ℝ)^d * success γ w t = (‖signal γ w t‖ * Real.sqrt ((n:ℝ)^d))^2 := by
    rw [success,mul_pow,Real.sq_sqrt (volume_pos n d).le,mul_comm]
  rw [hx]
  exact ⟨one_le_pow₀ hl,pow_le_pow_left₀ hp hu 2⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
