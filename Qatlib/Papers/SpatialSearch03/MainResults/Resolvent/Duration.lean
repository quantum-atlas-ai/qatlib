/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Speed
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Paid
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact duration inequalities and positive-time witnesses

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

variable (γ : ℝ) (w : V n d) {t : ℝ}

/-- A single positive time simultaneously reverses (108) and (109)
and beats any proposed positive bound on the uncharged duration. -/
theorem short_witness {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ 0 < success γ w t ∧
      t < ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) ∧
      t / success γ w t < Real.sqrt ((n : ℝ)^d) / ‖signal γ w t‖ ∧
      t / success γ w t < b := by
  have hn := NeZero.pos n
  let t := min (min (1/4 : ℝ) (ε / 2)) (b / (8 * (n : ℝ)^d))
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ min (1/4 : ℝ) (ε / 2) := min_le_left _ _
  have hs : t < 1/2 := (hu.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hr := (le_div_iff₀ (by positivity : 0 < 8 * (n : ℝ)^d)).mp
    (show t ≤ b / (8 * (n : ℝ)^d) from min_le_right _ _)
  obtain ⟨hp,hq,hc⟩ := short_time γ w ht hs
  refine ⟨t,ht,(hu.trans (min_le_right _ _)).trans_lt (by linarith),hp,?_,hq,
    hc.trans (by linarith)⟩
  have hx := (abs_le.mp (signal_window γ w t)).1
  rw [abs_of_pos ht] at hx
  linarith

/-- The original duration estimate with the initial overlap retained.
Charging one unit for each initialization restores the repetition inequality. -/
theorem charged_speed_limit (hg : 0 < γ) (ht : 0 ≤ t) :
    ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) - 1 ≤ t ∧
    Real.sqrt ((n : ℝ)^d) / ‖signal γ w t‖ ≤ (1 + t) / success γ w t := by
  have hx := (abs_le.mp (signal_window γ w t)).2
  rw [abs_of_nonneg ht] at hx
  have hp := (inv_pos.mpr (scale_pos n d)).trans_le (signal_floor γ w hg t)
  refine ⟨hx,?_⟩
  rw [div_le_div_iff₀ hp (success_pos hg w t),success,sq]
  nlinarith [mul_le_mul_of_nonneg_right hx hp.le]

/-- The displayed right side of (110), with N = n³, is violated
at arbitrarily small positive times even at the rate (101). -/
theorem duration_three_counterexample (w : V n 3) (a : ℝ) {x ε : ℝ}
    (hx : x < 0) (he : 0 < ε) :
    let g := continuum 3 + a / n
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ 0 < success g w t ∧
      t / success g w t < (n : ℝ)^2 / (8 * Real.pi^2 * continuum 3 * |x|) := by
  have hi : 0 < continuum 3 := lt_of_lt_of_le (by norm_num) (continuum_floor 3 le_rfl)
  have hn := NeZero.pos n
  have h : 0 < (n : ℝ)^2 / (8 * Real.pi^2 * continuum 3 * |x|) := by
    have hax := abs_pos.mpr (ne_of_lt hx)
    positivity
  obtain ⟨s,hs,ht',hp,_,_,hb⟩ := short_witness (continuum 3 + a / n) w h he
  exact ⟨s,hs,ht',hp,hb⟩

/-- The analogous witness for (115) at the rate (111), for every
nontrivial side length and every negative value of the putative root. -/
theorem duration_two_counterexample (w : V n 2) (hn : 1 < n) (A a : ℝ) {x ε : ℝ}
    (hx : x < 0) (he : 0 < ε) :
    let g := (4 * Real.pi)⁻¹ * Real.log ((n : ℝ)^2) + A + a
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ 0 < success g w t ∧
      t / success g w t < (n : ℝ)^2 / (4 * Real.pi * |x| * Real.log ((n : ℝ)^2)) := by
  have hl := Real.log_pos (one_lt_pow₀ (show (1 : ℝ) < n by exact_mod_cast hn)
    (by decide : (2 : ℕ) ≠ 0))
  have h : 0 < (n : ℝ)^2 / (4 * Real.pi * |x| * Real.log ((n : ℝ)^2)) := by
    have hax := abs_pos.mpr (ne_of_lt hx)
    have := NeZero.pos n
    positivity
  obtain ⟨s,hs,ht',hp,_,_,hb⟩ :=
    short_witness ((4 * Real.pi)⁻¹ * Real.log ((n : ℝ)^2) + A + a) w h he
  exact ⟨s,hs,ht',hp,hb⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
