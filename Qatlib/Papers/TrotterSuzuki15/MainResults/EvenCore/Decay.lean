/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Resolvent
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong decay of the powers of the bounded residual
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}


/-- Resolvent and residual share one squared norm budget,
by positivity on the dense original range. -/
theorem split_norm (d : ℕ) (z : Hilbert 1) :
    ‖inverseShift d z‖^2 + ‖residual d z‖^2 ≤ ‖z‖^2 := by
  refine (range_dense d).induction_on (p := fun x =>
    ‖inverseShift d x‖^2 + ‖residual d x‖^2 ≤ ‖x‖^2) z ?_ ?_
  · exact isClosed_le (((inverseShift d).continuous.norm.pow 2).add
      ((residual d).continuous.norm.pow 2)) (continuous_norm.pow 2)
  intro v
  rw [inverse_range,residual_range,rangeMap,LinearMap.comp_apply,
    ← norm_wave,← norm_wave,← norm_wave,shiftedWave,LinearMap.add_apply,
    Module.End.one_apply,norm_add_sq (𝕜 := ℂ),energy_pairing]
  have hx := sq_nonneg ‖momentum 0 v‖
  have hp := sq_nonneg ‖((Coupled.Schrodinger.position 0)^d) v‖
  linarith

/-- Powers of the residual are contractions. -/
theorem power_le (d n : ℕ) (z : Hilbert 1) : ‖(residual d ^ n) z‖ ≤ ‖z‖ := by
  induction n with
  | zero => rw [pow_zero,one_apply_eq_self]
  | succ n ih =>
    have h := split_norm d ((residual d ^ n) z)
    rw [pow_succ',mul_apply_eq_comp]
    refine le_trans ?_ ih
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

/-- Commutation with every polynomial power follows directly
from the complement identity. -/
theorem commute_inverse (d n : ℕ) (z : Hilbert 1) :
    inverseShift d ((residual d ^ n) z) = (residual d ^ n) (inverseShift d z) := by
  have hh : Commute (inverseShift d) (residual d) :=
    (Commute.one_right _).sub_right (Commute.refl _)
  exact DFunLike.congr_fun (hh.pow_right n).eq z

/-- The squared norms of successive residual powers on an
inverse image form a summable series. -/
theorem summable_residual (d : ℕ) (z : Hilbert 1) :
    Summable fun n : ℕ => ‖(residual d ^ n) (inverseShift d z)‖^2 := by
  have h (n : ℕ) :
      (∑ i ∈ Finset.range n, ‖(residual d ^ i) (inverseShift d z)‖^2) +
        ‖(residual d ^ n) z‖^2 ≤ ‖z‖^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc,← commute_inverse,pow_succ' (residual d) n,mul_apply_eq_comp]
      exact (add_le_add_right (split_norm _ _) _).trans ih
  exact summable_of_sum_range_le (fun n => sq_nonneg _)
    (fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans (h n))

/-- Strong convergence of residual powers on the range of
the bounded inverse. -/
theorem range_decay (d : ℕ) (z : Hilbert 1) :
    Tendsto (fun n : ℕ => (residual d ^ n) (inverseShift d z)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (summable_residual d z).tendsto_atTop_zero
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h

/-- The contractions tend strongly to zero on all of L². -/
theorem strong_decay (d : ℕ) (z : Hilbert 1) :
    Tendsto (fun n : ℕ => (residual d ^ n) z) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨v,hv⟩ := (inverse_dense d).exists_dist_lt z (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp (range_decay d v) (ε/2) (half_pos he)] with n hn
  refine (dist_triangle _ ((residual d ^ n) (inverseShift d v)) _).trans_lt ?_
  have hi : dist ((residual d ^ n) z) ((residual d ^ n) (inverseShift d v)) < ε/2 := by
    rw [dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at hv
    exact (power_le _ _ _).trans_lt hv
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
