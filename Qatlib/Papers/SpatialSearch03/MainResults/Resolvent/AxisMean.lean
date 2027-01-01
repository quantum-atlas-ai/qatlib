/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Axes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Conditional cosine moments from integration by parts

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- An observable invariant under the ith rotation has zero derivative there. -/
theorem along_fixed {i : Fin d} {f : Torus d → ℝ}
    (h : ∀ z t, f (turn i t * z) = f z) :
    AlongAxis i f (fun _ => 0) := by
  intro z t
  simp_rw [h]
  exact hasDerivAt_const _ _

/-- Angular mean of a cosine power weighted by an observable independent
of that axis. -/
def axisMean (i : Fin d) (f : Torus d → ℝ) (k : ℕ) :=
  ∫ z, cosinePair i z ^ k * f z ∂angular d

variable {i : Fin d} {f : Torus d → ℝ}

/-- The first mixed moment vanishes by rotational symmetry. -/
theorem axisMean_one (hf : Continuous f) (h : ∀ z t, f (turn i t * z) = f z) :
    axisMean i f 1 = 0 := by
  have a := (sinePair_derivative i).product (along_fixed h)
  have b := a.zero_mean ((sinePair_continuous i).mul hf)
    (((cosinePair_continuous i).mul hf).add ((sinePair_continuous i).mul continuous_const))
  simpa [axisMean] using b

/-- Integration by parts relates the (k+2)nd weighted moment to the kth. -/
theorem axisMean_step (hf : Continuous f) (h : ∀ z t, f (turn i t * z) = f z)
    (k : ℕ) :
    ((k:ℝ)+2) * axisMean i f (k+2) = 4*((k:ℝ)+1) * axisMean i f k := by
  let u := cosinePair i
  let v := sinePair i
  have cu : Continuous u := cosinePair_continuous i
  have cv : Continuous v := sinePair_continuous i
  have hx := ((sinePair_derivative i).product
    ((cosinePair_derivative i).power (k+1))).product (along_fixed h)
  have hy : AlongAxis i (fun z => v z * u z ^ (k+1) * f z)
      (fun z => ((k:ℝ)+2) * (u z ^ (k+2) * f z) - 4*((k:ℝ)+1) * (u z ^ k * f z)) := by
    intro z t
    convert hx z t using 1
    have hr : v (turn i t * z) ^ 2 = 4 - u (turn i t * z) ^ 2 :=
      eq_sub_of_add_eq' (pair_radius _ _)
    simp only [u,v] at hr ⊢
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    linear_combination ((k:ℝ)+1) * cosinePair i (turn i t * z)^k * f (turn i t * z) * hr
  have cq (m : ℕ) := (cu.pow m).mul hf
  have hb := hy.zero_mean ((cv.mul (cu.pow _)).mul hf)
    ((continuous_const.mul (cq _)).sub (continuous_const.mul (cq _)))
  have ci (a : ℝ) (l : ℕ) : Integrable (fun z => a * (u z ^ l * f z)) (angular d) :=
    angular_integrable (continuous_const.mul (cq l))
  rw [integral_sub (ci _ _) (ci _ _),integral_const_mul,integral_const_mul] at hb
  exact sub_eq_zero.mp hb

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
