/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.GainTrial
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.SearchState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform tracking on a truncated high-rate segment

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

/-- The same corrected state can be used up to any intermediate time,
with the improved constant valid only over that part of the descent. -/
theorem track_gain (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {Y q a t g : ℝ} (hq : 0 < q) (ht : t ∈ Set.Icc a (a+q*Y)) (hg : 0 < g)
    (he : ∀ u ∈ Set.Icc a t, γ u = coupling n d (coordinate Y q a u))
    (hc : ∀ u ∈ Set.Icc a t, g ≤ γ u) (z : QState (V n d)) :
    ‖toEuclidean_fromVec (walk w γ a t *ᵥ z -
      dynamical n d Y q a t • ground w (coordinate Y q a t))‖ ≤
      ‖toEuclidean_fromVec (z - ground w Y)‖ + 3*(pathBound d/g*(1+Y)/q) := by
  have hl (u : ℝ) (hu : u ∈ Set.Icc a t) : g ≤ coupling n d (coordinate Y q a u) :=
    (hc u hu).trans_eq (he u hu)
  have hs (u : ℝ) (hu : u ∈ Set.Icc a t) : u ∈ Set.Icc a (a+q*Y) :=
    ⟨hu.1,hu.2.trans ht.2⟩
  have hi := shift_gain w hq (hs a (Set.left_mem_Icc.mpr ht.1)) hg
    (hl _ (Set.left_mem_Icc.mpr ht.1))
  rw [coordinate_start,dynamical_start,one_smul] at hi
  have hf := shift_gain w hq ht hg (hl _ (Set.right_mem_Icc.mpr ht.1))
  have hr (u : ℝ) (hu : u ∈ Set.Icc a t) :
      ‖toEuclidean_fromVec (Complex.I • (H (γ u) w *ᵥ trial w Y q a u) +
        trialRate w Y q a u)‖ ≤ pathBound d/g / q^2 := by
    rw [he u hu]
    exact residual_gain w hg (coordinate_range hq (hs u hu)).1 (hl u hu)
  have hv := residual_input w h ht.1 (fun u _ => trial_deriv w Y q a u) hr z
  have hx : pathBound d/g/q^2*(t-a) ≤ pathBound d/g*(1+Y)/q := by
    have hp := pathBound_pos d
    calc
      _ ≤ pathBound d/g/q^2*(q*(1+Y)) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
      _ = _ := by field_simp
  refine (state_triangle _ (trial w Y q a t) _).trans ?_
  rw [state_symm (trial w Y q a t)]
  linarith [state_triangle z (ground w Y) (trial w Y q a a)]

/-- Restart the estimate at an intermediate time with an incoming
global phase. No intervention on the state is required. -/
theorem track_phase (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {Y q a t : ℝ} (hq : 0 < q) (ht : t ∈ Set.Icc a (a+q*Y))
    (he : ∀ u ∈ Set.Icc a t, γ u = coupling n d (coordinate Y q a u))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖toEuclidean_fromVec (searchState w γ t -
      (z*dynamical n d Y q a t) • ground w (coordinate Y q a t))‖ ≤
      ‖toEuclidean_fromVec (searchState w γ a - z • ground w Y)‖ +
      3*(pathBound d*(1+Y)/q) := by
  have hu := track_ground w h hq ht he (ground w Y)
  rw [sub_self,show toEuclidean_fromVec (0 : QState (V n d)) = 0 from rfl,norm_zero,
    zero_add] at hu
  refine (state_triangle _ (walk w γ a t *ᵥ (z • ground w Y)) _).trans ?_
  rw [← searchState_continue w h a t,← mulVec_sub,walk_norm w h,mulVec_smul,
    mul_smul,← smul_sub,state_smul,hz,one_mul]
  exact add_le_add (le_refl _) hu

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
