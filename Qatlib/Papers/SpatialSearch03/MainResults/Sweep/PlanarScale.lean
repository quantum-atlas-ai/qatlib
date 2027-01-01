/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.GainRange
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Marginal
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.LatSum1Log
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.FourthRoot
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An explicit logarithmic gain available on the square torus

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

open ThetaSums

/-- A logarithmic lower threshold for the high-rate sweep on the
square torus. -/
def planarGain (n : ℕ) : ℝ := (1+Real.log n)/(16*Real.pi)

/-- A convenient upper bound on the sweep rate, excluding the initial
linear offset. -/
def planarMaximum (n : ℕ) (L : ℝ) : ℝ := L + 2*(1+Real.log n)

/-- Eventually the first moment more than covers the desired gain. -/
theorem planarGain_available :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], 1 ≤ planarGain n ∧ 2*planarGain n ≤ latSum1 n 2 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 48,ht.eventually (eventually_ge_atTop (16*Real.pi)),
    ht.eventually (eventually_ge_atTop (1+8*Real.pi*marginalBudget 2 1))] with n hn h1 h2
  intro inst
  have hu := (abs_le.mp (planar_first_log hn)).1
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  have hp := Real.pi_pos
  unfold planarGain
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · field_simp at hu ⊢
    linarith

/-- The cap and the gain fit simultaneously inside the side-length
budget. The proof only needs logarithm squared to grow more slowly
than a linear function. -/
theorem planarGain_budget {L : ℝ} (hl : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, planarMaximum n L*planarGain n ≤ (n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (16*(L+2)))]
    with n hn hx
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have ha : 1+Real.log n ≤ 4*stretch n := by
    have hu := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp))
    rw [Real.log_sqrt (by positivity),Real.log_sqrt hp.le] at hu
    unfold stretch
    linarith
  have hg : planarGain n ≤ 1+Real.log n := by
    unfold planarGain
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_d2])
  have hm : planarMaximum n L ≤ (L+2)*(1+Real.log n) := by
    unfold planarMaximum
    linarith [mul_nonneg (zero_le_one.trans hl) he]
  have hs : (1+Real.log n)^2 ≤ 16*Real.sqrt n := by
    have hu := pow_le_pow_left₀ (by positivity) ha 2
    rw [mul_pow,stretch_sq] at hu
    linarith
  refine (mul_le_mul hm hg (by unfold planarGain; positivity) (by positivity)).trans ?_
  rw [mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ L+2)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg n),Real.sq_sqrt hp.le]

/-- An actual initial coordinate of square L times the width has a
logarithmic cap, uniformly in the marking. -/
theorem planarMaximum_rate {L Y : ℝ} (hl : 1 ≤ L) (hY : Y^2 = L*width n 2) :
    1 ≤ planarMaximum n L ∧ coupling n 2 Y ≤ planarMaximum n L := by
  have he := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (NeZero.pos n))
  have hs : Y^2/(n:ℝ)^2 ≤ L := by
    rw [div_le_iff₀ (volume_pos n 2),hY]
    exact mul_le_mul_of_nonneg_left (planar_width n) (zero_le_one.trans hl)
  unfold planarMaximum
  constructor <;> linarith [coupling_ceiling n 2 Y,latSum1_le_log (NeZero.pos n)]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
