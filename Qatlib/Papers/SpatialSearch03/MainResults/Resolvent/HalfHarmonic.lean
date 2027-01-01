/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RowQuadrature
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Cancellation of the first endpoint error in the harmonic sum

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

/-- The endpoint correction in the trapezoidal formula is exactly the
one needed for quadratic convergence of the harmonic sum. -/
def correctedHarmonic (n : ℕ) :=
  (∑ k ∈ Ico 1 n, (k:ℝ)⁻¹) + (n:ℝ)⁻¹/2 - log n

theorem correctedHarmonic_limit :
    Tendsto correctedHarmonic atTop (𝓝 eulerMascheroniConstant) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹/2) atTop (𝓝 0) := by
    simpa only [zero_div,Pi.inv_apply] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.div_const 2
  have hh := tendsto_harmonic_sub_log_add_one.add (ht.comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at hh
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact hh.congr fun k => by
    simp only [Function.comp_apply,correctedHarmonic,harmonic,Rat.cast_sum,Rat.cast_inv,
      sum_Ico_eq_sum_range,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    push_cast
    simp_rw [add_comm (1:ℝ)]
    ring

theorem logarithm_remainder {u : ℝ} (hu : 0 < u) :
    |u⁻¹/2 + (u+1)⁻¹/2 + log u - log (u+1)| ≤ (u^2)⁻¹ - ((u+1)^2)⁻¹ := by
  have hp : 0 < (u+1)⁻¹ := by positivity
  have hq : |(u+1)⁻¹| < 1 := by rw [abs_of_pos hp];exact inv_lt_one_of_one_lt₀ (by linarith)
  have hh := abs_log_sub_add_sum_range_le hq 2
  rw [abs_of_pos hp,show 1 - (u+1)⁻¹ = u/(u+1) by field_simp;ring,
    log_div hu.ne' (by positivity)] at hh
  norm_num [sum_range_succ] at hh
  have he : u⁻¹/2 + (u+1)⁻¹/2 + log u - log (u+1) =
      ((u+1)⁻¹ + ((u+1)⁻¹)^2/2 + (log u - log (u+1))) +
        1 / (2*u*(u+1)^2) := by field_simp;ring
  have h1 : |(u+1)⁻¹ + ((u+1)⁻¹)^2/2 + (log u - log (u+1))| ≤
      ((u+1)⁻¹)^3 / (u/(u+1)) := by simpa [inv_pow] using hh
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (show 0 < 1 / (2*u*(u+1)^2) by positivity)]
  refine (add_le_add_left h1 _).trans ?_
  field_simp
  linarith

theorem correctedHarmonic_step (hn : 0 < n) :
    |correctedHarmonic (n+1) - correctedHarmonic n| ≤
      ((n:ℝ)^2)⁻¹ - (((n+1:ℕ):ℝ)^2)⁻¹ := by
  rw [correctedHarmonic,correctedHarmonic,sum_Ico_succ_top hn,Nat.cast_add,Nat.cast_one]
  convert logarithm_remainder (show 0 < (n:ℝ) by exact_mod_cast hn) using 2
  ring

theorem correctedHarmonic_error (hn : 0 < n) :
    |correctedHarmonic n - eulerMascheroniConstant| ≤ ((n:ℝ)^2)⁻¹ := by
  have h {k : ℕ} (hk : n ≤ k) :
      |correctedHarmonic n - correctedHarmonic k| ≤ ((n:ℝ)^2)⁻¹ - ((k:ℝ)^2)⁻¹ := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      refine (abs_sub_le _ (correctedHarmonic k) _).trans ?_
      have he := correctedHarmonic_step (hn.trans_le hk)
      rw [abs_sub_comm] at he
      linarith
  refine le_of_tendsto ((tendsto_const_nhds.sub correctedHarmonic_limit).abs) ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (h hk).trans (sub_le_self _ (by positivity))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
