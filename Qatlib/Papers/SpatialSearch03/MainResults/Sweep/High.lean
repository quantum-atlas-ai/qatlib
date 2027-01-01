/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Asymptotics
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.LatticeSum2Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Adiabatic search in dimensions four and higher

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

/-- The square-root volume scale of section V in all dimensions above
four, for the full time-ordered walk. -/
theorem adiabatic_high (hd : 5 ≤ d) :
    RunsWithin d (fun n => Real.sqrt ((n:ℝ)^d)) := by
  have : NeZero d := ⟨by omega⟩
  refine runs_of_width (by omega) (D:=Real.sqrt ((4*3^d+1)/256)) (by positivity) ?_
  filter_upwards with n
  intro inst
  rw [width,mul_comm (Real.sqrt _),← Real.sqrt_mul (volume_pos _ _).le]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (latSum2_le (NeZero.pos n) hd) (volume_pos n d).le)

/-- The fourth-dimensional second moment is bounded by ln N once
the side length has logarithm at least one. -/
theorem fourth_width (n : ℕ) [NeZero n] (hn : 1 ≤ Real.log n) :
    width n 4 ≤ Real.sqrt ((n:ℝ)^4 * Real.log ((n:ℝ)^4)) := by
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (volume_pos _ _).le)
  rw [Real.log_pow,Nat.cast_ofNat]
  linarith [latSum2_le_log (NeZero.pos n)]

/-- An independent improvement for the changing-rate schedule, using
the second-moment width without a repetition factor. -/
theorem adiabatic_four :
    RunsWithin 4 (fun n => Real.sqrt ((n:ℝ)^4 * Real.log ((n:ℝ)^4))) := by
  refine runs_of_width (by decide) (D:=1) zero_lt_one ?_
  filter_upwards [(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)] with n hn
  intro inst
  rw [one_mul]
  exact fourth_width n hn

/-- Weakening to a larger time budget preserves every property of
the original schedule. -/
theorem RunsWithin.mono {f g : ℕ → ℝ} (h : RunsWithin d f)
    (hg : ∀ᶠ n in atTop, f n ≤ g n) : RunsWithin d g := by
  intro B ε σ hb he hs
  obtain ⟨M,C,hm,hc,hevt⟩ := h B ε σ hb he hs
  refine ⟨M,C,hm,hc,?_⟩
  filter_upwards [hevt,hg] with n h1 h2
  intro inst
  obtain ⟨T,γ,ht,ha⟩ := h1
  exact ⟨T,γ,ht.trans (mul_le_mul_of_nonneg_left h2 hc.le),ha⟩

/-- In particular the larger fourth-dimensional time bound printed
in section V follows. Here N is the fourth power of the side length. -/
theorem adiabatic_four_printed :
    RunsWithin 4 (fun n =>
      Real.sqrt ((n:ℝ)^4) * Real.sqrt (Real.log ((n:ℝ)^4)) * Real.log ((n:ℝ)^4)) := by
  apply adiabatic_four.mono
  have ht : Tendsto (fun n : ℕ => Real.log ((n:ℝ)^4)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  rw [Real.sqrt_mul (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hn

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
