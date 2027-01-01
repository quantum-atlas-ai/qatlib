/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SliceIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A concrete interval for the Euler constant used in the planar sum

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

theorem harmonic_step_nonneg (hn : 0 < n) :
    correctedHarmonic n ≤ correctedHarmonic (n+1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ ((n:ℝ)+1)/n := (le_div_iff₀ hp).mpr (by linarith)
  have he := self_le_sinh_iff.mpr (Real.log_nonneg hx)
  rw [sinh_eq,exp_neg,exp_log (by positivity),log_div (by positivity) hp.ne'] at he
  have hh : (((n:ℝ)+1)/n - (((n:ℝ)+1)/n)⁻¹) / 2 =
      (n:ℝ)⁻¹/2 + ((n:ℝ)+1)⁻¹/2 := by field_simp;ring
  rw [hh] at he
  rw [correctedHarmonic,correctedHarmonic,sum_Ico_succ_top hn,Nat.cast_add,Nat.cast_one]
  linarith

theorem harmonic_below_limit (hn : 0 < n) :
    correctedHarmonic n ≤ eulerMascheroniConstant := by
  apply ge_of_tendsto correctedHarmonic_limit
  filter_upwards [eventually_ge_atTop n] with k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (harmonic_step_nonneg (hn.trans_le hk))

theorem harmonic_partial_63 :
    4.7282659 < ∑ k ∈ Ico 1 (64:ℕ), (k:ℝ)⁻¹ ∧
    ∑ k ∈ Ico 1 (64:ℕ), (k:ℝ)⁻¹ < 4.728266 := by
  simp only [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]

theorem harmonic_interval :
    0.57719 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.57745 := by
  have hl := harmonic_below_limit (by decide : 0 < 64)
  have hu := (abs_le.mp (correctedHarmonic_error (by decide : 0 < 64))).1
  have he : log 64 = 6 * log 2 := by
    rw [show (64:ℝ) = 2^(6:ℕ) by norm_num,Real.log_pow]
    norm_num
  rw [correctedHarmonic,Nat.cast_ofNat,he] at hl hu
  obtain ⟨h1,h2⟩ := harmonic_partial_63
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
