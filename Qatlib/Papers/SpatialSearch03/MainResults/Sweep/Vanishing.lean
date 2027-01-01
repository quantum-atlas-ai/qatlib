/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.FourthRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sublinear search with vanishing speed and vanishing error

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

/-- A volume-independent constant for the slower, vanishing-error
three-dimensional search. -/
def slowConstant : ℝ := 6+40*(6*pathBound 3+2)

/-- At inverse tolerance r the prefactor grows at most as r². -/
theorem slow_prefactor {r : ℝ} (hr : 1 ≤ r) :
    timeCap 3 (r⁻¹/4) (8/r⁻¹) (pace 3 r⁻¹ r⁻¹) ≤ slowConstant*r^2 := by
  have hp := pathBound_pos 3
  have hx : 0 < r := zero_lt_one.trans_le hr
  have h1 := (inv_le_one_of_one_le₀ hr).trans (one_le_pow₀ (n:=2) hr)
  have h2 := mul_le_mul_of_nonneg_left (show 24+16*r ≤ 40*r by linarith)
    (by positivity : 0 ≤ (6*pathBound 3+2)*r)
  unfold timeCap pace slowConstant
  norm_num only [Nat.cast_ofNat,div_inv_eq_mul]
  linarith

/-- The normalized time upper bound, expressed as a fraction of the
volume, tends to zero. -/
theorem slow_time_limit :
    Tendsto (fun n : ℕ => slowConstant / Real.sqrt n) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop
    slowConstant

/-- The slower schedule has error and rate of change at most n⁻¹ᐟ⁴
and total runtime at most a constant times n⁵ᐟ². The lattice has n³
sites. The same rate cap B+7 works along the full sequence. -/
theorem adiabatic_vanishing_three {B : ℝ} (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ (T : ℝ) (γ : ℝ → ℝ),
      T/(n:ℝ)^3 ≤ slowConstant / Real.sqrt n ∧
      Adiabatic n 3 B (B+7) (stretch n)⁻¹ (stretch n)⁻¹ T γ := by
  filter_upwards [stretch_limit.eventually (eventually_ge_atTop 2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4*B)),
    eventually_gt_atTop 1] with n h1 h2 hn
  intro inst
  have hp : 0 < stretch n := by linarith
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨T,γ,ht,ha⟩ := accurate_three hn hb (inv_pos.mpr hp)
    (tolerance_size h1) (tolerance_ramp hp h2)
  refine ⟨T,γ,?_,ha⟩
  rw [div_le_iff₀ (volume_pos n 3)]
  refine ht.trans ((mul_le_mul_of_nonneg_right (slow_prefactor (by linarith : 1 ≤ stretch n))
    (sq_nonneg _)).trans ?_)
  rw [stretch_sq]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hv.le]

/-- In particular, for any positive fraction of the volume the
speed and error can vanish while beating that fraction eventually. -/
theorem sublinear_vanishing_three {B c : ℝ} (hb : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ (T : ℝ) (γ : ℝ → ℝ),
      T < c*(n:ℝ)^3 ∧ Adiabatic n 3 B (B+7) (stretch n)⁻¹ (stretch n)⁻¹ T γ := by
  filter_upwards [adiabatic_vanishing_three hb,slow_time_limit.eventually
    (gt_mem_nhds hc)] with n h1 h2
  intro inst
  obtain ⟨T,γ,ht,ha⟩ := h1
  exact ⟨T,γ,(div_lt_iff₀ (volume_pos n 3)).mp (ht.trans_lt h2),ha⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
