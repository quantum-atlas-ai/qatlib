/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerBoundary
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Haar integration by parts along a single angular coordinate

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- Rotate one circle of the torus by the prescribed angle. -/
def turn (i : Fin d) (t : ℝ) : Torus d := Pi.mulSingle i (Circle.exp t)

/-- The angular derivative along coordinate i, specified on the entire orbit. -/
def AlongAxis (i : Fin d) (f g : Torus d → ℝ) : Prop :=
  ∀ (z : Torus d) (t : ℝ), HasDerivAt (fun u => f (turn i u * z)) (g (turn i t * z)) t

/-- A continuous real observable on the compact torus is integrable. -/
theorem angular_integrable {f : Torus d → ℝ} (hf : Continuous f) :
    Integrable f (angular d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The angular derivative of a continuous observable has zero mean
when that derivative too is continuous. The bound is uniform in the angle. -/
theorem AlongAxis.zero_mean {i : Fin d} {f g : Torus d → ℝ}
    (h : AlongAxis i f g) (hf : Continuous f) (hg : Continuous g) :
    ∫ z, g z ∂angular d = 0 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hf' (t : ℝ) : Continuous (fun z => f (turn i t * z)) :=
    hf.comp (continuous_const.mul continuous_id)
  have hg' (t : ℝ) : Continuous (fun z => g (turn i t * z)) :=
    hg.comp (continuous_const.mul continuous_id)
  have hx := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=angular d) (F:=fun t z => f (turn i t * z))
    (F':=fun t z => g (turn i t * z)) (bound:=fun _ => C)
    (x₀:=(0:ℝ)) (s:=Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t => (hf' t).aestronglyMeasurable)
    (angular_integrable (hf' 0)) (hg' 0).aestronglyMeasurable
    (Eventually.of_forall fun z t _ => hC _ (Set.mem_univ _)) (integrable_const _)
    (Eventually.of_forall fun z t _ => h z t)
  have hy := hx.2
  simp_rw [integral_mul_left_eq_self] at hy
  exact hy.unique (hasDerivAt_const _ _)

/-- The product rule along a torus rotation. -/
theorem AlongAxis.product {i : Fin d} {f g u v : Torus d → ℝ}
    (h : AlongAxis i f g) (k : AlongAxis i u v) :
    AlongAxis i (fun z => f z * u z) (fun z => g z * u z + f z * v z) :=
  fun z t => (h z t).mul (k z t)

/-- The power rule along a torus rotation. -/
theorem AlongAxis.power {i : Fin d} {f g : Torus d → ℝ}
    (h : AlongAxis i f g) (k : ℕ) :
    AlongAxis i (fun z => f z ^ k) (fun z => k * f z ^ (k-1) * g z) :=
  fun z t => (h z t).fun_pow k

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
