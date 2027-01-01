/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.TestInequality
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LogGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The second moment as a lower bound for time-dependent search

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

/-- The reciprocal-energy test has norm equal to the width. The
formal inverse at the zero mode vanishes. -/
theorem inverse_size (n d : ℕ) [NeZero n] :
    Real.sqrt (∑ m : V n d, (energy m)⁻¹ ^ 2) = width n d := by
  rw [← add_sum_erase _ _ (mem_univ 0),energy_zero,_root_.inv_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  change Real.sqrt (∑ m ∈ rest n d, (energy m)⁻¹ ^ 2) = _
  rw [← width_sq,Real.sqrt_sq (show 0 ≤ width n d from Real.sqrt_nonneg _)]

/-- The product of the symbol with its reciprocal is bounded by one,
including at the zero mode. -/
theorem inverse_kinetic (m : V n d) : |(energy m)⁻¹ * energy m| ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [inv_mul_cancel₀ (energy_pos hm).ne',abs_one]

/-- The endpoint cost of the inverse test grows at most quadratically
in the side length. -/
theorem inverse_cap [NeZero d] (m : V n d) : |(energy m)⁻¹| ≤ (n:ℝ)^2/16 := by
  by_cases hm : m = 0
  · rw [hm,energy_zero,_root_.inv_zero,abs_zero]
    positivity
  rw [abs_of_pos (inv_pos.mpr (energy_pos hm))]
  have hx := inv_anti₀ (div_pos (by norm_num) (volume_pos n 2)) (mode_floor (show m ∈ rest n d from
    mem_erase.mpr ⟨hm,mem_univ _⟩))
  rwa [inv_div] at hx

/-- The same width that controls the explicit tracking algorithm
bounds all continuous nonincreasing schedules up to two endpoint costs.
The rate above the threshold R need never be bounded. -/
theorem width_lower [NeZero d] (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {p R t : ℝ} (ht : 0 ≤ t) (hm : AntitoneOn γ (Set.Icc 0 t)) (hend : 0 ≤ γ t)
    (hp : 0 < p) (hn : 4 ≤ p*(n:ℝ)^d) (hh : p ≤ hit w γ t)
    (hr : 4*ThetaSums.latSum1 n d ≤ R) (hR : 0 < R) (hs : 4*(n:ℝ)^2 ≤ p * (R*(n:ℝ)^d)) :
    width n d * (p/16) ≤ R*t+(n:ℝ)^2/8 := by
  have hu := test_monotone w h ht hm hend hp hn hh hr hR hs
    zero_le_one inverse_kinetic (by positivity) inverse_cap
  rw [inverse_size] at hu
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
