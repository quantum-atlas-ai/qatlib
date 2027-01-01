/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Small
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Ordinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Distinguishing the absence of quadratic speedup from the absence of all speedup

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- Exclusion of every fixed multiple of square-root-volume time,
at every fixed positive success, for the entire family of descents. -/
def NoQuadratic (d : ℕ) : Prop :=
  ∀ p C : ℝ, 0 < p → 0 < C → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∀ (w : V n d) (γ : ℝ → ℝ) (t : ℝ), Continuous γ → 0 ≤ t →
    AntitoneOn γ (Set.Icc 0 t) → 0 ≤ γ t → p ≤ hit w γ t →
    C*Real.sqrt ((n:ℝ)^d) < t

/-- A time lower bound growing strictly faster than square root of
volume excludes full quadratic speedup. -/
theorem RequiresTime.no_quadratic {f : ℕ → ℝ} (h : RequiresTime d f)
    (hg : ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, A*Real.sqrt ((n:ℝ)^d) < f n) :
    NoQuadratic d := by
  intro p C hp hc
  obtain ⟨D,hd,hD⟩ := h p hp
  filter_upwards [hD,hg (D*C) (mul_pos hd hc)] with n hn h1
  intro inst w γ t hγ ht hm he hh
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [← mul_assoc]
  exact h1.trans_le (hn w γ t hγ ht hm he hh)

/-- The elementary logarithm bound used to compare planar search
time with the square-root-volume scale. -/
theorem log_le_root (n : ℕ) [NeZero n] : 1+Real.log n ≤ 2*Real.sqrt n := by
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)
  have h := Real.log_le_sub_one_of_pos hp
  rw [Real.log_sqrt (by positivity)] at h
  linarith

/-- On a cycle the lower bound grows as the number of sites. -/
theorem no_quadratic_one : NoQuadratic 1 := by
  apply requires_one.no_quadratic
  intro A ha
  filter_upwards [(Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_gt_atTop A)]
    with n hn
  rw [pow_one]
  have hh : A < Real.sqrt n := hn
  nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]

/-- Even allowing arbitrary initial rates the planar lower bound
outgrows every fixed multiple of the side length. -/
theorem no_quadratic_two : NoQuadratic 2 := by
  apply requires_two.no_quadratic
  intro A ha
  filter_upwards [eventually_gt_atTop 0,(Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_gt_atTop (2*A))]
    with n hn hx
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 2*A < Real.sqrt n := hx
  have hl := Real.log_nonneg hn'
  have h : A*(1+Real.log n) < n := by
    refine (mul_le_mul_of_nonneg_left (log_le_root n) ha.le).trans_lt ?_
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
  rw [Real.sqrt_sq (by positivity),lt_div_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_right h (by positivity : 0 < (n:ℝ))]

/-- In three dimensions sublinear search and failure to reach
square-root-volume time hold simultaneously. -/
theorem no_quadratic_three : NoQuadratic 3 := by
  apply requires_three.no_quadratic
  intro A ha
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (A^2))] with n hn hx
  have hh : A^2 < (n:ℝ) := hx
  apply lt_of_pow_lt_pow_left₀ 2 (sq_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith [mul_lt_mul_of_pos_right hh (by positivity : 0 < (n:ℝ)^3)]

/-- The same exclusion follows in the marginal dimension from the
logarithmic divergence of the second moment. -/
theorem no_quadratic_four : NoQuadratic 4 := by
  apply requires_four.no_quadratic
  intro A _
  have hx : Tendsto (fun n : ℕ => Real.sqrt (Real.log ((n:ℝ)^4))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0,hx.eventually (eventually_gt_atTop A)] with n hn hh
  rw [Real.sqrt_mul (by positivity),mul_comm A]
  exact mul_lt_mul_of_pos_left hh (by positivity)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
