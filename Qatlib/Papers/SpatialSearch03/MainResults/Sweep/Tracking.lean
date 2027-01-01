/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Cancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform ground-state tracking up to every sweep time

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

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Interchanging the two states preserves the physical distance. -/
theorem state_symm {ι : Type} [Fintype ι] (u v : QState ι) :
    ‖toEuclidean_fromVec (u-v)‖ = ‖toEuclidean_fromVec (v-u)‖ :=
  norm_sub_rev (toEuclidean_fromVec u) (toEuclidean_fromVec v)

/-- Distance between the phased ground state and the trial state. -/
theorem trial_shift (w : V n d) {Y q a t : ℝ} (hq : 0 < q) (ht : t ∈ Set.Icc a (a+q*Y)) :
    ‖toEuclidean_fromVec (dynamical n d Y q a t • ground w (coordinate Y q a t) -
      trial w Y q a t)‖ ≤ pathBound d * (1+Y)/q := by
  have hy := coordinate_range hq ht
  rw [trial,shape,← smul_sub,sub_sub_cancel,state_smul,dynamical_norm,one_mul,
    state_smul,norm_mul,Complex.norm_I,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hq,one_mul,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((correction_norm w hy.1).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hy.2 _) (pathBound_pos d).le)) hq.le

/-- A rate need only agree with the decreasing prescription on this
interval. Earlier times may implement a different continuous ramp. -/
theorem propagate_trial (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate)
    {Y q a t : ℝ} (hq : 0 < q) (ht : t ∈ Set.Icc a (a+q*Y))
    (he : ∀ u ∈ Set.Icc a t, rate u = coupling n d (coordinate Y q a u))
    (z : QState (V n d)) :
    ‖toEuclidean_fromVec (walk w rate a t *ᵥ z - trial w Y q a t)‖ ≤
      ‖toEuclidean_fromVec (z - trial w Y q a a)‖ + pathBound d * (1+Y)/q := by
  have hr (u : ℝ) (hu : u ∈ Set.Icc a t) :
      ‖toEuclidean_fromVec (Complex.I • (H (rate u) w *ᵥ trial w Y q a u) +
        trialRate w Y q a u)‖ ≤ pathBound d / q^2 := by
    rw [he u hu]
    exact trial_residual_bound w (coordinate_range hq ⟨hu.1,hu.2.trans ht.2⟩).1
  refine (residual_input w h ht.1 (fun u _ => trial_deriv w Y q a u) hr z).trans
    (add_le_add (le_refl _) ?_)
  calc
    _ ≤ pathBound d / q^2 * (q*(1+Y)) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2])
        (div_nonneg (pathBound_pos d).le (sq_nonneg _))
    _ = _ := by field_simp

/-- The exact walk tracks the entire path, with two endpoint corrections
and the integrated residual each charged at most once. -/
theorem track_ground (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate)
    {Y q a t : ℝ} (hq : 0 < q) (ht : t ∈ Set.Icc a (a+q*Y))
    (he : ∀ u ∈ Set.Icc a t, rate u = coupling n d (coordinate Y q a u))
    (z : QState (V n d)) :
    ‖toEuclidean_fromVec (walk w rate a t *ᵥ z -
      dynamical n d Y q a t • ground w (coordinate Y q a t))‖ ≤
      ‖toEuclidean_fromVec (z - ground w Y)‖ + 3*(pathBound d*(1+Y)/q) := by
  have hi := trial_shift w (Y:=Y) hq (Set.left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [coordinate_start,dynamical_start,one_smul] at hi
  refine (state_triangle _ (trial w Y q a t) _).trans ?_
  rw [state_symm (trial w Y q a t)]
  have hu := (state_triangle z (ground w Y) (trial w Y q a a)).trans
    (add_le_add (le_refl _) hi)
  linarith [trial_shift w hq ht,propagate_trial w h hq ht he z]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
