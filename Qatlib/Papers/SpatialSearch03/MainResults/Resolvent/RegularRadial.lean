/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AngularTaylor
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SquareMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Removing the radial singularity in the angular mean

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


open Real

/-- The power map on the unit interval is Lipschitz with constant p.
This treats the first and second moment by the same argument. -/
theorem powers_difference {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (p : ℕ) :
    |a^p - b^p| ≤ (p:ℝ) * |a-b| := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,pow_succ,show a^p*a-b^p*b = (a^p-b^p)*a + b^p*(a-b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (pow_nonneg hb p),Nat.cast_succ]
    have h1 := (mul_le_of_le_one_right (abs_nonneg (a^p-b^p)) ha').trans ih
    have h2 := mul_le_of_le_one_left (abs_nonneg (a-b)) (pow_le_one₀ (n:=p) hb hb')
    linarith

variable [NeZero d] {x : Space d}

/-- A dimension-dependent bound on the taper at a fixed radius. -/
theorem angular_taper (hx : x ∈ cell d) (hr : 0 < ‖x‖) (j : ℕ) :
    taper j (scaled (angles x))^d ≤ 4*d / (((2:ℝ)^j)^2 * ‖x‖^2) := by
  obtain ⟨hl,hu⟩ := scaled_range (angles x)
  obtain ⟨hp,hq,h⟩ := taper_range j hl hu
  refine (pow_le_of_le_one hp hq (NeZero.ne d)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  have hb := (angular_band hx).1
  rw [band_scaled] at hb
  have he : ‖x‖^2 ≤ 4*d * scaled (angles x) := by linarith [sq_nonneg ‖x‖]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (sq_nonneg ((2:ℝ)^j))) hp).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*(d:ℝ))]

/-- A smoothed reciprocal at any nonzero point of the cube is bounded
by the inverse squared radius. -/
theorem smooth_radial (hx : x ∈ cell d) (hr : 0 < ‖x‖) (j : ℕ) :
    ‖x‖^2 * smooth j (angles x) ≤ 1 := by
  have he := (angular_band hx).1
  have hb : 0 < band (angles x) := lt_of_lt_of_le (by positivity) he
  have hp := (taper_range j (scaled_range (angles x)).1 (scaled_range (angles x)).2).1
  rw [smooth_error j hb,← mul_div_assoc,div_le_iff₀ hb]
  linarith [sq_nonneg ‖x‖,mul_nonneg (sq_nonneg ‖x‖) (pow_nonneg hp d)]

/-- Uniform relative error bound for the smooth approximation away
from zero. The second term vanishes at a fixed positive radius. -/
theorem smooth_radial_error (hx : x ∈ cell d) (hr : 0 < ‖x‖) (j : ℕ) :
    |‖x‖^2 * smooth j (angles x) - radialFactor| ≤
      π^2 * ‖x‖^2 + 4*d / (((2:ℝ)^j)^2 * ‖x‖^2) := by
  have he := (angular_band hx).1
  have hb : 0 < band (angles x) := lt_of_lt_of_le (by positivity) he
  have hp := (taper_range j (scaled_range (angles x)).1 (scaled_range (angles x)).2).1
  have hu : ‖x‖^2 / band (angles x) ≤ 1 :=
    (div_le_iff₀ hb).mpr (by linarith [sq_nonneg ‖x‖])
  have hm := mul_le_of_le_one_right (pow_nonneg hp d) hu
  have ht := angular_taper hx hr j
  have hz := mul_nonneg (pow_nonneg hp d) (div_nonneg (sq_nonneg ‖x‖) hb.le)
  obtain ⟨h1,h2⟩ := abs_le.mp (radial_error hx hr)
  rw [smooth_error j hb,div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hm hz h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
