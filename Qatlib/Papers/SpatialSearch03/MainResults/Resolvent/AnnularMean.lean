/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AnnularControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Coefficient of logarithmic divergence of the angular regularizations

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
variable {p : ℕ} {k : ℝ}

/-- Sphere area times the inverse quadratic coefficient to power p. -/
def logCoefficient (d p : ℕ) := (d:ℝ) * ballFactor p * radialFactor^p

/-- An explicit constant independent of the cutoff scale. -/
def logBudget (d p : ℕ) :=
  ballFactor p + (d:ℝ) * ballFactor p * (p*π^2 + 4*p*d) + 16^p

variable [NeZero d]

/-- The integrated error is bounded over all dyadic truncations with k ≥ 4. -/
theorem envelope_budget (hd : d = 2*p) (hk : 4 ≤ k) :
    Integrable (errorEnvelope d p k) ∧
    (∫ x, errorEnvelope d p k x) ≤ logBudget d p := by
  have hp : 0 < k := by linarith
  have hc : Integrable ((closedBall (0 : Space d) k⁻¹).indicator
      (fun _ => k^d)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hr := radial_integrable (d:=d) (inv_pos.mpr hp) (remainder_integrable d p hp)
  have hu : Integrable ((cell d).indicator (fun _ => (16:ℝ)^p)) :=
    (integrable_indicator_iff (cell_measurable d)).mpr (integrableOn_const (finite_cell d))
  refine ⟨(hc.add hr).add hu,?_⟩
  have hi : Integrable (fun x : Space d =>
      (closedBall 0 k⁻¹).indicator (fun _ : Space d => k^d) x +
      radial d k⁻¹ (1/4) (radialRemainder d p k) ‖x‖) := hc.add hr
  unfold errorEnvelope logBudget
  rw [integral_add hi hu,integral_add hc hr,
    integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,small_ball_volume hd hp,
    radial_integral hd (inv_pos.mpr hp),integral_indicator_const _ (cell_measurable d),
    smul_eq_mul,cell_volume,one_mul]
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (remainder_integral d p hk)
    (mul_nonneg (Nat.cast_nonneg _) (ballFactor_pos _).le)) _) _

/-- The angular regularization has coefficient d V_d (4π²)^(-p)
multiplying log k when d = 2p. The bounded error uses the real
integral of the full cell rather than a sampling assumption. -/
theorem annular_mean (hd : d = 2*p) (hj : 4 ≤ (2:ℝ)^j) :
    |(∫ z : Torus d, smooth j z ^ p ∂angular d) -
      logCoefficient d p * Real.log ((2:ℝ)^j / 4)| ≤ logBudget d p := by
  let k := (2:ℝ)^j
  have hk : 0 < k := by unfold k;positivity
  let g := fun x : Space d => radial d k⁻¹ (1/4) (logKernel p) ‖x‖
  let f := (cell d).indicator (angularMoment j p)
  have hi := moment_integrable hd j
  have hg : Integrable g := radial_integrable (inv_pos.mpr hk) (logKernel_integrable p hk)
  obtain ⟨ha,hb⟩ := envelope_budget hd hj
  have h1 : (∫ z : Torus d, smooth j z ^ p ∂angular d) = ∫ x, f x := by
    rw [angular_chart (f:=fun z : Torus d => smooth j z ^ p) ((smooth_continuous d j).pow p)]
    exact (integral_indicator (cell_measurable d)).symm
  have h2 : logCoefficient d p * Real.log ((2:ℝ)^j / 4) = ∫ x, g x := by
    unfold g
    rw [radial_integral hd (inv_pos.mpr hk),logKernel_integral p hj]
    simp only [logCoefficient,mul_assoc]
  rw [h1,h2,← integral_sub hi hg]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hi.sub hg).abs ha ?_).trans hb)
  exact fun x => global_envelope hd j x

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
