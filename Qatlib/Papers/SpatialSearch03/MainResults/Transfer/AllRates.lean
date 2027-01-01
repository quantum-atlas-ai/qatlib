/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Ceiling
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FiniteCenter
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Nonpositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An all-coupling probability ceiling at the marginal dimension

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

open ThetaSums

/-- Outside the finite critical window, a bounded hopping rate
forces inverse-logarithmic success or less in dimension four. -/
theorem marginal_off {γ g : ℝ} (hg : 0 ≤ g) (hγ : 0 < γ)
    (hcap : γ < 2*latSum1 n 4) (hn : ¬ Near n 4 γ g 1)
    (w : V n 4) (t : ℝ) :
    success γ w t*g ≤ ((2*infraredFactor 4+4)*32)^2 := by
  have hp := scale_pos n 4
  have hx : Real.sqrt g ≤ Real.sqrt ((n:ℝ)^4) * |γ-latSum1 n 4| := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,← sq,Real.sq_sqrt (volume_pos n 4).le]
    unfold Near clock at hn
    rw [abs_mul,abs_of_pos (volume_pos n 4),one_mul,Real.sqrt_mul (volume_pos n 4).le] at hn
    exact (not_le.mp hn).le
  have hh : γ+1 ≤ 32 := by
    have hu := latSum1_le (d:=4) (NeZero.pos n) (by decide)
    norm_num at hu
    linarith
  have hu : ‖signal γ w t‖ * Real.sqrt g ≤ (2*infraredFactor 4+4)*32 := by
    refine (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact (response (by decide) hγ w t).trans
      (mul_le_mul_of_nonneg_left hh (by linarith [infraredFactor_nonneg 4]))
  have hh' := pow_le_pow_left₀ (by positivity) hu 2
  rwa [mul_pow,Real.sq_sqrt hg,← success] at hh'

/-- Near, far, nonpositive and arbitrarily large couplings all
satisfy a single inverse-logarithmic probability bound. -/
theorem marginal_all :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ (γ : ℝ) (w : V n 4) (t : ℝ),
        success γ w t*Real.log ((n:ℝ)^4) ≤ C := by
  obtain ⟨N,h⟩ := marginal_finite_center 1 zero_le_one
  let D := bound 4
  let W : ℝ := (4*(1*D+1))^2*D^3
  let F := ((2*infraredFactor 4+4)*32)^2
  refine ⟨max W (max F 16),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro inst γ w t
  let g := Real.log ((n:ℝ)^4)
  have hv := volume_pos n 4
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hg : 0 ≤ g := Real.log_nonneg (one_le_pow₀ hn')
  by_cases he : Near n 4 γ g 1
  · obtain ⟨_,_,_,_,_,hu,_⟩ := h n hn γ he
    exact (hu w t).trans (le_max_left _ _)
  apply le_max_of_le_right
  have hs : success γ w t*g ≤ (n:ℝ)^4*success γ w t := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_sub_one_of_pos hv).trans (sub_le_self _ zero_le_one)) (sq_nonneg _)
  rcases le_or_gt γ 0 with hγ|hγ
  · exact le_max_of_le_right ((hs.trans (nonpositive_rate hγ w t)).trans (by norm_num))
  rcases lt_or_ge γ (2*latSum1 n 4) with hc|hc
  · exact le_max_of_le_left (marginal_off hg hγ hc he w t)
  · apply le_max_of_le_right
    refine hs.trans ?_
    have hx := pow_le_pow_left₀ (by positivity) (high_coupling γ w hγ hc t) 2
    rw [mul_pow,Real.sq_sqrt hv.le] at hx
    unfold success
    linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
