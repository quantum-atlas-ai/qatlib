/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.MatrixCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform error control by the Schrödinger residual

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

/-- Triangle inequality in the same Euclidean representation as the walk. -/
theorem state_triangle {ι : Type} [Fintype ι] (u v z : QState ι) :
    ‖toEuclidean_fromVec (u-z)‖ ≤ ‖toEuclidean_fromVec (u-v)‖ +
      ‖toEuclidean_fromVec (v-z)‖ :=
  norm_sub_le_norm_sub_add_norm_sub (toEuclidean_fromVec u) (toEuclidean_fromVec v)
    (toEuclidean_fromVec z)

/-- Homogeneity of the physical norm for complex coefficients. -/
theorem state_smul {ι : Type} [Fintype ι] (c : ℂ) (u : QState ι) :
    ‖toEuclidean_fromVec (c • u)‖ = ‖c‖ * ‖toEuclidean_fromVec u‖ :=
  norm_smul c (toEuclidean_fromVec u)

/-- Uniform residual control on a closed interval bounds the distance
from a moving test state to exact Schrödinger evolution. -/
theorem residual_bound (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate)
    {v v' : ℝ → QState (V n d)} {a t C : ℝ} (hat : a ≤ t)
    (hv : ∀ u ∈ Set.Icc a t, HasDerivAt v (v' u) u)
    (hr : ∀ u ∈ Set.Icc a t,
      ‖toEuclidean_fromVec (Complex.I • (H (rate u) w *ᵥ v u) + v' u)‖ ≤ C) :
    ‖toEuclidean_fromVec (walk w rate a t *ᵥ v a - v t)‖ ≤ C*(t-a) := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => toEuclidean_fromVec (walk w rate u t *ᵥ v u))
    (f':=fun u => toEuclidean_fromVec (walk w rate u t *ᵥ
      (Complex.I • (H (rate u) w *ᵥ v u) + v' u)))
    (C:=C) (fun u hu => (residual_deriv w h u t (hv u hu)).hasDerivWithinAt)
    (fun u hu => by rw [walk_norm w h]; exact hr u hu)
    (convex_Icc a t) (Set.right_mem_Icc.mpr hat) (Set.left_mem_Icc.mpr hat)
  rw [walk_self,one_mulVec,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hat)] at he
  exact he

/-- The estimate allows any incoming state and charges its distance to
the initial test vector exactly once. -/
theorem residual_input (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate)
    {v v' : ℝ → QState (V n d)} {a t C : ℝ} (hat : a ≤ t)
    (hv : ∀ u ∈ Set.Icc a t, HasDerivAt v (v' u) u)
    (hr : ∀ u ∈ Set.Icc a t,
      ‖toEuclidean_fromVec (Complex.I • (H (rate u) w *ᵥ v u) + v' u)‖ ≤ C)
    (z : QState (V n d)) :
    ‖toEuclidean_fromVec (walk w rate a t *ᵥ z - v t)‖ ≤
      ‖toEuclidean_fromVec (z - v a)‖ + C*(t-a) := by
  refine (state_triangle _ (walk w rate a t *ᵥ v a) _).trans ?_
  rw [← mulVec_sub,walk_norm w h]
  exact add_le_add (le_refl _) (residual_bound w h hat hv hr)

/-- For any continuous ramp the uniform state moves by at most elapsed
time divided by the square root of the volume. -/
theorem ramp_bound (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate)
    {a t : ℝ} (hat : a ≤ t) :
    ‖toEuclidean_fromVec (walk w rate a t *ᵥ Uniform (V n d) - Uniform (V n d))‖ ≤
      (Real.sqrt ((n:ℝ)^d))⁻¹*(t-a) := by
  refine residual_bound w h (v:=fun _ => Uniform (V n d)) (v':=fun _ => 0)
    hat (fun u _ => hasDerivAt_const u _) fun u _ => ?_
  rw [add_zero,H_uniform,state_smul,state_smul,Complex.norm_I,norm_neg,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos n d),
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket w),mul_one,one_mul]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
