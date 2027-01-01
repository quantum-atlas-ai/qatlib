/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Torus
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# From angular Haar measure to the unit cube of momenta

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (MeasureTheory.volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Cartesian chart for the normalized angular variables. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A half-open fundamental cube, with one representative of each angle. -/
def cell (d : ℕ) : Set (Space d) :=
  {x | ∀ i, x i ∈ Set.Ioc (-(1:ℝ)/2) (1/2)}

/-- Momentum angles in units of one complete revolution. -/
def angles (x : Space d) : Torus d :=
  fun i => Circle.exp (2 * Real.pi * x i)

/-- The quotient from real coordinates to the unit circles is continuous. -/
theorem angles_continuous (d : ℕ) : Continuous (angles (d:=d)) := by
  unfold angles
  fun_prop

/-- Coordinatewise quotient from the additive torus. -/
def imageAngles (u : UnitAddTorus (Fin d)) : Torus d := fun i => AddCircle.toCircle (u i)

/-- A continuous angular average can be evaluated by the normalized
additive torus. Translation invariance makes the two averages equal. -/
theorem image_integral {f : Torus d → ℝ} (h : Continuous f) :
    ∫ z, f z ∂angular d = ∫ x : UnitAddTorus (Fin d), f (imageAngles x) := by
  let F := fun (u : UnitAddTorus (Fin d)) (z : Torus d) => f (imageAngles u * z)
  have hi : Continuous (imageAngles (d:=d)) :=
    continuous_pi fun i => AddCircle.continuous_toCircle.comp (continuous_apply i)
  have hc : Continuous (Function.uncurry F) := h.comp ((hi.comp continuous_fst).mul continuous_snd)
  have hg : Integrable (Function.uncurry F) (MeasureTheory.volume.prod (angular d)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hx (z : Torus d) : ∫ u, F u z = ∫ u, f (imageAngles u) := by
    let v : UnitAddTorus (Fin d) := fun i => (AddCircle.homeomorphCircle one_ne_zero).symm (z i)
    have he : (fun u => F u z) = fun u => f (imageAngles (u + v)) := by
      funext u
      apply congrArg f
      funext i
      have hz : AddCircle.toCircle (v i) = z i := by
        rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
        exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _
      simp only [imageAngles,Pi.add_apply,Pi.mul_apply,AddCircle.toCircle_add,hz]
    rw [he]
    exact integral_add_right_eq_self (fun u => f (imageAngles u)) v
  have hy (u : UnitAddTorus (Fin d)) : ∫ z, F u z ∂angular d = ∫ z, f z ∂angular d :=
    integral_mul_left_eq_self f (imageAngles u)
  have eq := integral_integral_swap hg
  simp_rw [hy,hx] at eq
  simpa using eq

/-- The fundamental cube is measurable. -/
theorem cell_measurable (d : ℕ) : MeasurableSet (cell d) := by
  unfold cell
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (by fun_prop)

/-- Equality of the normalized angular and Euclidean representations
of the grid symbol. The cube has side one, so there is no volume factor. -/
theorem angular_chart {f : Torus d → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂angular d = ∫ x in cell d, f (angles x) := by
  let A := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (-(1:ℝ)/2) (1/2)}
  have ha : MeasurableSet A := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  let F := fun x : Fin d → ℝ => f (fun i => Circle.exp (2*Real.pi*x i))
  have he := (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding) (A.indicator F)
  rw [image_integral hf,UnitAddTorus.integral_preimage _ (fun _ => -(1:ℝ)/2)]
  have he' (x : Fin d → ℝ) : f (imageAngles fun i => (x i : UnitAddCircle)) = F x := by
    apply congrArg f
    funext i
    change AddCircle.toCircle (x i : UnitAddCircle) = _
    rw [AddCircle.toCircle_apply_mk,div_one]
  simp_rw [show -(1:ℝ)/2 + 1 = 1/2 by norm_num,he']
  rw [← integral_indicator ha,← integral_indicator (cell_measurable d)]
  rw [← he]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ cell d
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x.ofLp ∈ A from hx)]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x.ofLp ∉ A from hx)]

/-- Normalized volume of the cube. -/
theorem cell_volume (d : ℕ) : MeasureTheory.volume.real (cell d) = 1 := by
  have he := angular_chart (d:=d) (f:=fun _ => (1:ℝ)) continuous_const
  simpa using he.symm

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
