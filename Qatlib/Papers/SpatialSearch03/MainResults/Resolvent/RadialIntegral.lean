/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RadialBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Annular integration against the Euclidean radial Jacobian

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


open Real Metric
open scoped ENNReal

variable {p : ℕ} {a b : ℝ} {f : ℝ → ℝ}

/-- Volume of the unit ball in dimension 2p. -/
def ballFactor (p : ℕ) : ℝ := π^p / (p.factorial : ℝ)

/-- Positive radial normalization in even dimension. -/
theorem ballFactor_pos (p : ℕ) : 0 < ballFactor p :=
  div_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Change of variables for a radial integrand whose Jacobian has been
divided out in advance. The support avoids the origin. -/
def radial (d : ℕ) (a b : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (Set.Ioc a b).indicator (fun s => f s / s^(d-1)) r

/-- The radial Jacobian cancels exactly on this support. -/
theorem radial_cancel (d : ℕ) (ha : 0 < a) (b : ℝ) (f : ℝ → ℝ) :
    (fun r : ℝ => r^(d-1) • radial d a b f r) = (Set.Ioc a b).indicator f := by
  funext r
  by_cases h : r ∈ Set.Ioc a b
  · have hp := ha.trans h.1
    rw [radial,Set.indicator_of_mem h,Set.indicator_of_mem h,smul_eq_mul]
    field_simp
  · rw [radial,Set.indicator_of_notMem h,Set.indicator_of_notMem h,smul_zero]

variable [NeZero d]

/-- Radial lifting preserves integrability on the supporting annulus. -/
theorem radial_integrable (ha : 0 < a) (h : IntegrableOn f (Set.Ioc a b)) :
    Integrable (fun x : Space d => radial d a b f ‖x‖) := by
  rw [integrable_fun_norm_addHaar,finrank_euclideanSpace_fin,radial_cancel _ ha]
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr h).integrableOn

/-- Unit-ball volume in the real Lebesgue normalization. -/
theorem unit_ball_volume (hd : d = 2*p) :
    MeasureTheory.volume.real (ball (0 : Space d) 1) = ballFactor p := by
  have h : Module.finrank ℝ (Space d) = 2*p := (finrank_euclideanSpace_fin ..).trans hd
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even h,ENNReal.ofReal_one,one_pow,
    one_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- The exact main radial measure in even dimension. -/
theorem radial_integral (hd : d = 2*p) (ha : 0 < a) (b : ℝ) (f : ℝ → ℝ) :
    (∫ x : Space d, radial d a b f ‖x‖) =
    (d:ℝ) * ballFactor p * ∫ r in Set.Ioc a b, f r := by
  have hs : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ h => ha.trans h.1
  rw [integral_fun_norm_addHaar,finrank_euclideanSpace_fin,radial_cancel _ ha,
    setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right hs,
    unit_ball_volume hd,nsmul_eq_mul,smul_eq_mul]
  ring

/-- The inner ball contributes a bounded amount at the dyadic cap. -/
theorem small_ball_volume (hd : d = 2*p) (ha : 0 < a) :
    MeasureTheory.volume.real (closedBall (0 : Space d) a⁻¹) * a^d = ballFactor p := by
  have h : Module.finrank ℝ (Space d) = 2*p := (finrank_euclideanSpace_fin ..).trans hd
  rw [Measure.real,InnerProductSpace.volume_closedBall_of_dim_even h,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_pos.mpr ha).le,
    ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin]
  rw [mul_right_comm,← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,one_mul]
  rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
