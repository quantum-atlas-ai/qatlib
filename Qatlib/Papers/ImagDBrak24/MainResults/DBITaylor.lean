/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.DBICooling

@[expose] public section

/-!
# The skewness term in the exact QITE-DBI energy

Equation (101) of arXiv:2412.04554v2 follows from an explicit
cubic remainder for every nonnegative rotation duration. A negative
third central moment gives strict improvement over the linear cooling
estimate whenever the cubic correction is small enough.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.DBITaylor

open Filter
open scoped Asymptotics Topology
open Qatlib.Papers.ImagDBrak24.MainResults.DBIMoments
open Qatlib.Papers.ImagDBrak24.MainResults.DBICooling

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ψ : ι → ℂ} {s : ℝ}

/-- A bound on the cubic correction depending only on two central moments. -/
def cubic (lam : ι → ℝ) (ψ : ι → ℂ) : ℝ :=
  4 / 3 * energyVariance lam ψ ^ 2 +
    Real.sqrt (energyVariance lam ψ) * |third lam ψ|

/-- Equation (101) with explicit coefficient and no small-step hypothesis. -/
theorem cubic_remainder (lam : ι → ℝ) (hψ : IsState ψ) (hs : 0 ≤ s) :
    |expectedEnergy lam (dbiStep lam s ψ) - expectedEnergy lam ψ +
        2 * s * energyVariance lam ψ - s ^ 2 * third lam ψ| ≤ cubic lam ψ * s ^ 3 := by
  let V := energyVariance lam ψ
  let r := Real.sqrt V
  let x := s * r
  have hv : 0 ≤ V := energyVariance_nonneg lam hψ
  have hx : 0 ≤ x := by unfold x r; positivity
  have ha : |2 * s * (1 - Real.sinc (2 * x)) * V| ≤ (4 / 3 * V ^ 2) * s ^ 3 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.sinc_le_one _))) hv)]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sinc_error (2 * x))
      (show 0 ≤ 2 * s by positivity)) hv
    refine h.trans_eq ?_
    rw [mul_pow, show x ^ 2 = s ^ 2 * V by rw [show x = s * r from rfl, mul_pow,
      show r ^ 2 = V from Real.sq_sqrt hv]]
    ring
  have hb : |s ^ 2 * (Real.sinc x ^ 2 - 1) * third lam ψ| ≤ r * |third lam ψ| * s ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sinc_bounds x hx).2 (sq_nonneg s)) (abs_nonneg _)).trans_eq
      (by unfold x; ring)
  rw [energy_change lam hψ]
  change |-2 * s * Real.sinc (2 * x) * V + s ^ 2 * Real.sinc x ^ 2 * third lam ψ +
    2 * s * V - s ^ 2 * third lam ψ| ≤ _
  rw [show -2 * s * Real.sinc (2 * x) * V + s ^ 2 * Real.sinc x ^ 2 * third lam ψ +
    2 * s * V - s ^ 2 * third lam ψ =
      2 * s * (1 - Real.sinc (2 * x)) * V + s ^ 2 * (Real.sinc x ^ 2 - 1) * third lam ψ by ring]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by rw [← add_mul]; rfl))

/-- The right-hand asymptotic expansion has the third central moment
as its quadratic coefficient. -/
theorem second_order (lam : ι → ℝ) (hψ : IsState ψ) :
    (fun s => expectedEnergy lam (dbiStep lam s ψ) -
      (expectedEnergy lam ψ - 2 * s * energyVariance lam ψ + s ^ 2 * third lam ψ))
        =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
  apply Asymptotics.IsBigO.of_bound (cubic lam ψ)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : 0 < s := hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos h 3)]
  convert cubic_remainder lam hψ h.le using 2
  ring

/-- A precise small-step version of the negative-skewness observation.
The strict inequality in the step condition forces the third moment
to be negative. -/
theorem strict_cooling (lam : ι → ℝ) (hψ : IsState ψ) (hs : 0 < s)
    (hstep : cubic lam ψ * s < -third lam ψ) :
    expectedEnergy lam (dbiStep lam s ψ) < expectedEnergy lam ψ - 2 * s * energyVariance lam ψ := by
  have hb := (abs_le.mp (cubic_remainder lam hψ hs.le)).2
  have ht := mul_lt_mul_of_pos_right hstep (pow_pos hs 2)
  linarith

end Qatlib.Papers.ImagDBrak24.MainResults.DBITaylor
