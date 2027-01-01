/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DenseCurve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vanishing error throughout the dense range

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

/-- The explicit sufficient condition √n log n = o(np), including all
fixed positive edge probabilities. -/
def DenseRange (f : ℕ → unitInterval) :=
  (∀ᶠ n in atTop, 0 < scale n (f n)) ∧
    Tendsto (fun n : ℕ => Real.sqrt n*Real.log n/scale n (f n)) atTop (𝓝 0)

/-- Every constant positive probability is in the dense range. -/
theorem constant_dense (p : unitInterval) (hp : 0 < (p:ℝ)) :
    DenseRange (fun _ => p) := by
  constructor
  · filter_upwards [eventually_gt_atTop 0] with n hn
    unfold scale
    positivity
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have hu : Tendsto (fun n : ℕ => Real.log n/Real.sqrt n) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact ht.comp tendsto_natCast_atTop_atTop
  have hv := hu.div_const (p:ℝ)
  rw [zero_div] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold scale
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- Ceilings can be retained in the dense bound. -/
theorem DenseRange.rounded (h : DenseRange f) :
    Tendsto (fun n : ℕ => Real.sqrt n*depth n/scale n (f n)) atTop (𝓝 0) := by
  have ht := h.2.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [h.1] with n hn
    positivity
  filter_upwards [h.1,depth_upper] with n hn hk
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg n)]) hn.le

/-- The trace and rooted-power estimates apply throughout this range. -/
theorem DenseRange.high (h : DenseRange f) : HighDegree f := by
  refine ⟨h.1,squeeze_zero' ?_ ?_ h.rounded⟩
  · filter_upwards [h.1] with n hn
    positivity
  filter_upwards [h.1,eventually_ge_atTop 1] with n hn he
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast he)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hs) hn.le

/-- Quadratic errors stay small after accumulation for O(√n) time. -/
theorem DenseRange.second (h : DenseRange f) :
    Tendsto (fun n : ℕ => Real.sqrt n * spread n (f n)^2) atTop (𝓝 0) := by
  have hu := h.rounded.const_mul 64
  rw [mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [h.1] with n hn
  rw [spread,div_pow,width_sq _ hn.le]
  field_simp

/-- Uniform vanishing of the probability error on every fixed
multiple of the search window. -/
theorem DenseRange.window (h : DenseRange f) (T : ℝ) :
    Tendsto (fun n => windowError n (f n) T) atTop (𝓝 0) := by
  have hu := h.high.vanish.const_mul 3
  unfold windowError
  simpa only [mul_zero,add_zero] using
    ((hu.add ((hu.add h.second).const_mul (2*T))).add rho_limit).const_mul 2

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
