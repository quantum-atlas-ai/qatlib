/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Asymptotics
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The literal no-speedup assertion tested on the three-dimensional torus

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

/-- In three dimensions the second moment gives at most the square of
the side length for the width. -/
theorem third_width (n : ℕ) [NeZero n] : width n 3 ≤ (n:ℝ)^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [width_sq_volume]
  have hp := Nat.cast_nonneg (α:=ℝ) n
  calc
    _ ≤ (n:ℝ)^3*n :=
      mul_le_mul_of_nonneg_left (by linarith [third_square_bound n]) (by positivity)
    _ = _ := by ring

/-- A common decreasing hopping schedule on the three-dimensional
torus achieves fixed accuracy in time O(n²), where the volume is n³. -/
theorem adiabatic_three : RunsWithin 3 (fun n => (n:ℝ)^2) := by
  refine runs_of_width (by decide) (D:=1) zero_lt_one ?_
  filter_upwards with n
  intro inst
  rw [one_mul]
  exact third_width n

/-- A quadratic budget in the side length beats every positive
fraction of the three-dimensional volume. -/
theorem beats_volume (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^2 < c*(n:ℝ)^3 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (C/c)),eventually_gt_atTop 0] with n hn hn'
  have h : C < (n:ℝ)*c := (div_lt_iff₀ hc).mp hn
  linarith [mul_lt_mul_of_pos_right h (by positivity : 0 < (n:ℝ)^2)]

/-- Independent counterexample to the literal absence of any adiabatic
speedup in d below four. The cap on the hopping rate is uniform even as
the target fraction of volume tends to zero. This result itself gives
no square-root-volume upper bound. -/
theorem adiabatic_speedup_three {B ε σ : ℝ} (hb : 0 < B) (he : 0 < ε) (hs : 0 < σ) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ (T : ℝ) (γ : ℝ → ℝ), T < c*(n:ℝ)^3 ∧ Adiabatic n 3 B M ε σ T γ := by
  obtain ⟨M,C,hm,_,h⟩ := adiabatic_three B ε σ hb he hs
  refine ⟨M,hm,fun c hc => ?_⟩
  filter_upwards [h,beats_volume C hc] with n hn ht
  intro inst
  obtain ⟨T,γ,hT,ha⟩ := hn
  exact ⟨T,γ,hT.trans_lt ht,ha⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
