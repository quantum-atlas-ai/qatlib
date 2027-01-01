/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Lower
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Resources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Matching lower times in dimensions three and above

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

/-- A single rate threshold works for all volumes when d is at
least three. -/
theorem threshold_high (n : ℕ) [NeZero n] (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) :
    Threshold n d p (4*((3^(d+1)+1)/16)+4/p) := by
  have : NeZero d := ⟨by omega⟩
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  refine ⟨by positivity,?_,?_⟩
  · linarith [ThetaSums.latSum1_le (d:=d) (NeZero.pos n) hd,div_pos (by norm_num : (0:ℝ)<4) hp]
  calc
    _ ≤ 4*(n:ℝ)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) (by norm_num)
    _ = p*(4/p*(n:ℝ)^d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (volume_pos _ _).le) hp.le

/-- It suffices in these dimensions to compare the target time
scale with n² plus the width. -/
theorem requires_of_scale (hd : 3 ≤ d) {f : ℕ → ℝ} {D : ℝ} (hp : 0 < D)
    (h : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], f n ≤ D*((n:ℝ)^2 + width n d)) :
    RequiresTime d f := by
  apply requires_of_threshold (by omega)
  intro p hp'
  let R : ℝ := 4*((3^(d+1)+1)/16)+4/p
  have hr : 0 < R := by unfold R; positivity
  refine ⟨R*D,mul_pos hr hp,?_⟩
  filter_upwards [h] with n hn
  intro inst
  refine ⟨R,threshold_high n hd hp',?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn hr.le

/-- On a cubic lattice constant success requires time Ω(n²) even
when the initial coupling can depend arbitrarily on n. -/
theorem requires_three : RequiresTime 3 (fun n => (n:ℝ)^2) := by
  apply requires_of_scale (by decide) (D:=1) zero_lt_one
  filter_upwards with n
  intro inst
  rw [one_mul]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- For dimensions five and higher the lower time is at least of
order the square root of volume. -/
theorem requires_high (hd : 5 ≤ d) :
    RequiresTime d (fun n => Real.sqrt ((n:ℝ)^d)) := by
  have hd' : 0 < d := by omega
  refine requires_of_scale (by omega) (D:=8*d) (by positivity) ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  intro inst
  exact (width_floor hn hd').trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))

/-- The logarithmic factor in four dimensions is forced by the
full nonzero spectrum. -/
theorem requires_four :
    RequiresTime 4 (fun n => Real.sqrt ((n:ℝ)^4 * Real.log ((n:ℝ)^4))) := by
  have hp := logFactor_pos
  refine requires_of_scale (by decide) (D:=Real.sqrt (4*logFactor)) (by positivity) ?_
  filter_upwards with n
  intro inst
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) (Real.sqrt_nonneg _))
  rw [width,← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [Real.log_pow,Nat.cast_ofNat]
  have he := (div_le_iff₀ hp).mp (log_le_latSum2 n)
  linarith [mul_le_mul_of_nonneg_left he (volume_pos n 4).le]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
