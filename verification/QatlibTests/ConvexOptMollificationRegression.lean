/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ConvexOpt18.MainResults.Mollification.SubgradientTransfer

/-!
# Euclidean mollification regression

The tests smooth the nonsmooth convex objective x ↦ |x₀| in dimension two at
positive width. They exercise the displacement bound in the coordinate sup
norm and transfer a gradient estimate perturbed in one coordinate from a
distinct nearby point.
-/

set_option warningAsError true

open MeasureTheory Set
open scoped BigOperators ContDiff Gradient RealInnerProductSpace
open Qatlib.Papers.ConvexOpt18.MainResults

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The absolute value of the first coordinate of a two-dimensional vector. -/
private def objective (x : E) : ℝ := |x 0|

/-- The first-coordinate absolute value is one-Lipschitz in Euclidean distance. -/
private theorem objective_lipschitz : LipschitzWith 1 objective := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [objective, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
    (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)).trans (PiLp.norm_apply_le (x - y) 0)

/-- The absolute value of the first coordinate is a convex objective. -/
private theorem objective_convex : ConvexOn ℝ univ objective := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  simpa [objective, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x 0) (b * y 0)

example : (∫ z : E, radialMollifier (1 / 4) z) = 1 :=
  (radial_mollifier_normalized (n := 2) (show (0 : ℝ) < 1 / 4 by norm_num)).2.2

example : ContDiff ℝ ∞ (mollify (1 / 4) objective) :=
  mollify_cont_diff (by norm_num) objective_lipschitz.continuous

example : ConvexOn ℝ univ (mollify (1 / 4) objective) :=
  mollify_convex_on (by norm_num) objective_lipschitz.continuous objective_convex

example (x y : E) :
    |mollify (1 / 4) objective x - mollify (1 / 4) objective y| ≤
      ‖(WithLp.ofLp (x - y) : Fin 2 → ℝ)‖ :=
  mollify_abs_sub_le (δ := 1 / 4) (by norm_num) objective_lipschitz.continuous
    (bound := fun v => ‖(WithLp.ofLp v : Fin 2 → ℝ)‖)
    (fun u v => (abs_abs_sub_abs_le_abs_sub (u 0) (v 0)).trans
      (norm_le_pi_norm (WithLp.ofLp (u - v)) 0)) x y

example : |mollify (1 / 4) objective (PiLp.single 2 0 1) -
    objective (PiLp.single 2 0 1)| ≤ 1 / 4 := by
  simpa using mollify_uniform_error (by norm_num : (0 : ℝ) < 1 / 4) objective_lipschitz
    (PiLp.single 2 0 1)

example :
    let y : E := PiLp.single 2 1 (1 / 2)
    let g := ∇ (mollify (1 / 4) objective) y
    let gEstimate := g + PiLp.single 2 0 1
    let q : E := PiLp.single 2 0 2
    objective 0 + ⟪gEstimate, q⟫ - ‖(WithLp.ofLp q : Fin 2 → ℝ)‖ -
      4 * (2 : ℝ) * (1 / 2) - 2 * (1 / 4) ≤ objective q := by
  dsimp only
  let y : E := PiLp.single 2 1 (1 / 2)
  let g := ∇ (mollify (1 / 4) objective) y
  have hg : HasGradientAt (mollify (1 / 4) objective) g y :=
    ((mollify_cont_diff (by norm_num) objective_lipschitz.continuous).differentiable
      (by simp) y).hasGradientAt
  have hy (i : Fin 2) : |y i - (0 : E) i| ≤ 1 / 2 := by
    fin_cases i <;> norm_num [y, PiLp.single_apply, PiLp.zero_apply]
  have hErr : (∑ i : Fin 2, |(g + PiLp.single 2 0 1 : E) i - g i|) ≤ 1 := by
    norm_num [Fin.sum_univ_two, PiLp.add_apply, PiLp.single_apply]
  simpa only [g, y, sub_zero, Nat.cast_ofNat, NNReal.coe_one, mul_one, one_mul] using
    mollified_gradient_approx_subgradient (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) objective_lipschitz objective_convex hy hg hErr
      (PiLp.single 2 0 2)
