/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Local adiabatic clocks and mesh error

A convex interpolation gives the Hamiltonian path. A positive supplied gap along
the parameter determines the clock density and its reciprocal velocity, as in
[RolandCerf2002], Eq. (16). A gap floor and a gap Lipschitz bound control the
quadrature error when elapsed time is computed on a parameter mesh.

The clock discretization estimates elapsed time. A dynamical adiabatic error
criterion and the spectral lower bound for the Hamiltonian remain separate inputs.
-/

@[expose] public section

namespace Qatlib.Concepts.AdiabaticFlow.SpectralGapSchedule

open MeasureTheory
open scoped BigOperators

/-- The endpoint Hamiltonians with weights `1 - s` and `s`. -/
def interpolate {E : Type*} [AddCommGroup E] [Module ℝ E] (initial final : E) (s : ℝ) : E :=
  (1 - s) • initial + s • final

/-- The affine path takes the prescribed endpoint values. -/
theorem interpolate_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E] (initial final : E) :
    interpolate initial final 0 = initial ∧ interpolate initial final 1 = final := by
  simp [interpolate]

/-- Real interpolation preserves the Hermitian property of its endpoints. -/
theorem interpolate_hermitian {ι : Type*} {initial final : Matrix ι ι ℂ}
    (hInitial : initial.IsHermitian) (hFinal : final.IsHermitian) (s : ℝ) :
    (interpolate initial final s).IsHermitian := by
  exact (hInitial.smul (rfl : IsSelfAdjoint (1 - s))).add
    (hFinal.smul (rfl : IsSelfAdjoint s))

/-- A parameter increment multiplies the endpoint difference. -/
theorem interpolate_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (initial final : E) (s t : ℝ) :
    interpolate initial final s - interpolate initial final t = (s - t) • (final - initial) := by
  unfold interpolate
  module

/-- The path is Lipschitz in the operator norm, with the endpoint difference as its constant. -/
theorem norm_interpolate_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (initial final : E) (s t : ℝ) :
    ‖interpolate initial final s - interpolate initial final t‖ = |s - t| * ‖final - initial‖ := by
  rw [interpolate_sub, norm_smul, Real.norm_eq_abs]

/-- Time spent per unit change in the parameter along a positive-gap path. -/
noncomputable def clockDensity (rate : ℝ) (gap : ℝ → ℝ) (s : ℝ) : ℝ :=
  rate⁻¹ * (gap s)⁻¹ ^ 2

/-- The corresponding speed for the physical-time evolution of the parameter. -/
def parameterSpeed (rate : ℝ) (gap : ℝ → ℝ) (s : ℝ) : ℝ := rate * gap s ^ 2

/-- Positive gap and rate make the time density the reciprocal of the parameter speed. -/
theorem clockDensity_mul_speed {rate : ℝ} {gap : ℝ → ℝ} (s : ℝ)
    (ratePos : 0 < rate) (gapPos : 0 < gap s) :
    clockDensity rate gap s * parameterSpeed rate gap s = 1 := by
  unfold clockDensity parameterSpeed
  field_simp [ratePos.ne', gapPos.ne']

/-- The elapsed clock time from the starting parameter. -/
noncomputable def timeAt (rate : ℝ) (gap : ℝ → ℝ) (start s : ℝ) : ℝ :=
  ∫ x in start..s, clockDensity rate gap x

/-- The inverse-square density is continuous for a continuous positive gap. -/
theorem continuous_clockDensity (rate : ℝ) {gap : ℝ → ℝ}
    (continuousGap : Continuous gap) (positive : ∀ s, 0 < gap s) :
    Continuous (clockDensity rate gap) :=
  continuous_const.mul ((continuousGap.inv₀ fun s => (positive s).ne').pow 2)

/-- Differentiating the accumulated clock returns its inverse-square density. -/
theorem hasDerivAt_timeAt (rate start s : ℝ) {gap : ℝ → ℝ}
    (continuousGap : Continuous gap) (positive : ∀ x, 0 < gap x) :
    HasDerivAt (timeAt rate gap start) (clockDensity rate gap s) s := by
  have hd := continuous_clockDensity rate continuousGap positive
  exact intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
    hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt

/-- A path obeying the local speed condition advances its accumulated clock at unit rate. -/
theorem hasDerivAt_timeAt_comp {rate start t : ℝ} {gap parameter : ℝ → ℝ}
    (ratePos : 0 < rate) (continuousGap : Continuous gap) (positive : ∀ x, 0 < gap x)
    (velocity : HasDerivAt parameter (parameterSpeed rate gap (parameter t)) t) :
    HasDerivAt (fun u => timeAt rate gap start (parameter u)) 1 t := by
  have h := (hasDerivAt_timeAt rate start (parameter t) continuousGap positive).comp t velocity
  rwa [clockDensity_mul_speed _ ratePos (positive _)] at h

/-- On a positive interval, the inverse-square function has slope bounded by `2 / floor³`. -/
theorem inv_sq_difference_le {floor x y : ℝ} (floorPos : 0 < floor)
    (hx : floor ≤ x) (hy : floor ≤ y) :
    |x⁻¹ ^ 2 - y⁻¹ ^ 2| ≤ 2 * floor⁻¹ ^ 3 * |x - y| := by
  have xPos := floorPos.trans_le hx
  have yPos := floorPos.trans_le hy
  have invX := inv_anti₀ floorPos hx
  have invY := inv_anti₀ floorPos hy
  have dx : 0 ≤ x⁻¹ := inv_nonneg.mpr xPos.le
  have dy : 0 ≤ y⁻¹ := inv_nonneg.mpr yPos.le
  have recip : x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by
    field_simp [xPos.ne', yPos.ne']
  have product : x⁻¹ * y⁻¹ ≤ floor⁻¹ ^ 2 := by
    rw [pow_two]
    exact mul_le_mul invX invY dy (inv_nonneg.mpr floorPos.le)
  have total : x⁻¹ + y⁻¹ ≤ 2 * floor⁻¹ := by linarith
  calc
    |x⁻¹ ^ 2 - y⁻¹ ^ 2| = |x⁻¹ - y⁻¹| * (x⁻¹ + y⁻¹) := by
      rw [show x⁻¹ ^ 2 - y⁻¹ ^ 2 = (x⁻¹ - y⁻¹) * (x⁻¹ + y⁻¹) by ring,
        abs_mul, abs_of_nonneg (add_nonneg dx dy)]
    _ = (|x - y| * (x⁻¹ * y⁻¹)) * (x⁻¹ + y⁻¹) := by
      rw [recip, abs_mul, abs_sub_comm y x, abs_of_nonneg (mul_nonneg dx dy)]
    _ ≤ (|x - y| * floor⁻¹ ^ 2) * (2 * floor⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left product (abs_nonneg _)) total
        (add_nonneg dx dy) (by positivity)
    _ = _ := by ring

/-- A gap floor and gap Lipschitz bound give an explicit time-density Lipschitz constant. -/
theorem clockDensity_difference_le {rate floor L : ℝ} {gap : ℝ → ℝ}
    (ratePos : 0 < rate) (floorPos : 0 < floor) (gapFloor : ∀ s, floor ≤ gap s)
    (gapDiff : ∀ s t, |gap s - gap t| ≤ L * |s - t|) (s t : ℝ) :
    |clockDensity rate gap s - clockDensity rate gap t| ≤
      (2 * rate⁻¹ * floor⁻¹ ^ 3 * L) * |s - t| := by
  unfold clockDensity
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr ratePos.le)]
  calc
    _ ≤ rate⁻¹ * (2 * floor⁻¹ ^ 3 * |gap s - gap t|) :=
      mul_le_mul_of_nonneg_left (inv_sq_difference_le floorPos (gapFloor s) (gapFloor t))
        (inv_nonneg.mpr ratePos.le)
    _ ≤ rate⁻¹ * (2 * floor⁻¹ ^ 3 * (L * |s - t|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gapDiff s t) (by positivity))
        (inv_nonneg.mpr ratePos.le)
    _ = _ := by ring

/-- A left-endpoint clock step has absolute error bounded by the squared step width. -/
theorem left_step_error {density : ℝ → ℝ} (continuousDensity : Continuous density)
    {L a b : ℝ} (nonneg : 0 ≤ L) (ordered : a ≤ b)
    (difference : ∀ x y, |density x - density y| ≤ L * |x - y|) :
    |(∫ x in a..b, density x) - density a * (b - a)| ≤ L * (b - a) ^ 2 := by
  have integralDiff : (∫ x in a..b, density x) - density a * (b - a) =
      ∫ x in a..b, density x - density a := by
    rw [intervalIntegral.integral_sub (continuousDensity.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (b - a)]
  rw [integralDiff, ← Real.norm_eq_abs]
  have pointwise : ∀ x ∈ Set.uIoc a b, ‖density x - density a‖ ≤ L * (b - a) := by
    intro x hx
    rw [Set.uIoc_of_le ordered] at hx
    rw [Real.norm_eq_abs]
    apply (difference x a).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) nonneg
  simpa only [abs_of_nonneg (sub_nonneg.mpr ordered), mul_assoc, pow_two] using
    intervalIntegral.norm_integral_le_of_norm_le_const pointwise

/-- Accumulate each clock step using the density at the left endpoint. -/
noncomputable def leftClock (density : ℝ → ℝ) (mesh : ℕ → ℝ) (steps : ℕ) : ℝ :=
  ∑ j ∈ Finset.range steps, density (mesh j) * (mesh (j + 1) - mesh j)

/-- The elapsed-time discretization error is bounded by the maximum mesh step times the
parameter interval length and the density Lipschitz constant. -/
theorem leftClock_error {density : ℝ → ℝ} (continuousDensity : Continuous density)
    {L maxWidth : ℝ} (nonneg : 0 ≤ L)
    (difference : ∀ x y, |density x - density y| ≤ L * |x - y|)
    (mesh : ℕ → ℝ) (ordered : Monotone mesh) (steps : ℕ)
    (width : ∀ j < steps, mesh (j + 1) - mesh j ≤ maxWidth) :
    |(∫ x in mesh 0..mesh steps, density x) - leftClock density mesh steps| ≤
      L * maxWidth * (mesh steps - mesh 0) := by
  have splitIntegral : (∑ j ∈ Finset.range steps, ∫ x in mesh j..mesh (j + 1), density x) =
      ∫ x in mesh 0..mesh steps, density x := by
    rw [← Nat.Ico_zero_eq_range]
    exact intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le steps)
      (fun j _ => continuousDensity.intervalIntegrable (mesh j) (mesh (j + 1)))
  have telescope (n : ℕ) : ∑ j ∈ Finset.range n, (mesh (j + 1) - mesh j) = mesh n - mesh 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [← splitIntegral, leftClock, ← Finset.sum_sub_distrib, ← telescope steps, Finset.mul_sum,
    ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [Real.norm_eq_abs]
  have increasing := ordered (Nat.le_succ j)
  apply (left_step_error continuousDensity nonneg increasing difference).trans
  rw [pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (width j (Finset.mem_range.mp hj)) (sub_nonneg.mpr increasing))
    nonneg

/-- A clock built from a gapped Hamiltonian path has an explicit elapsed-time mesh budget. -/
theorem timeAt_leftClock_error {rate floor L maxWidth : ℝ} {gap : ℝ → ℝ}
    (ratePos : 0 < rate) (floorPos : 0 < floor) (nonneg : 0 ≤ L)
    (continuousGap : Continuous gap) (gapFloor : ∀ s, floor ≤ gap s)
    (difference : ∀ x y, |gap x - gap y| ≤ L * |x - y|)
    (mesh : ℕ → ℝ) (ordered : Monotone mesh) (steps : ℕ)
    (width : ∀ j < steps, mesh (j + 1) - mesh j ≤ maxWidth) :
    |timeAt rate gap (mesh 0) (mesh steps) - leftClock (clockDensity rate gap) mesh steps| ≤
      (2 * rate⁻¹ * floor⁻¹ ^ 3 * L) * maxWidth * (mesh steps - mesh 0) :=
  leftClock_error (continuous_clockDensity rate continuousGap
      (fun s => floorPos.trans_le (gapFloor s))) (by positivity)
    (clockDensity_difference_le ratePos floorPos gapFloor difference)
    mesh ordered steps width

end Qatlib.Concepts.AdiabaticFlow.SpectralGapSchedule
