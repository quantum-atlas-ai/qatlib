/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Polynomial
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.NumberLevel
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The compact test domain is isometric and dense in the physical space
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger


/-- The one-mode configuration space in its single real coordinate. -/
def axis : Configuration 1 ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

/-- The real coordinate is evaluation at the only index. -/
theorem axis_apply (x : Configuration 1) : axis x = x 0 := by
  have h := congrArg (fun y : Configuration 1 => y 0) (axis.symm_apply_apply x)
  exact (show axis.symm (axis x) 0 = axis x from OrthonormalBasis.singleton_repr _ _).symm.trans h

/-- Smooth compactly supported tests in their one-mode
Schwartz realization, with no change of units. -/
def lift : Packet →ₗ[ℂ] Wave 1 where
  toFun f := (f.compact.comp_homeomorph axis.toHomeomorph).toSchwartzMap
    (f.smooth.comp axis.toContinuousLinearEquiv.contDiff)
  map_add' f g := by apply Wave.ext; intro x; rfl
  map_smul' c f := by apply Wave.ext; intro x; rfl

/-- Evaluation in the real coordinate. -/
theorem lift_apply (v : Packet) (x : Configuration 1) : lift v x = v (x 0) := by
  rw [← axis_apply]
  rfl

/-- The image in ordinary L² of the real-line tests. -/
def includeTest : Packet →ₗ[ℂ] Hilbert 1 := (inclusion 1).comp lift

/-- The map is an isometry for the two concrete Lebesgue
norms. The coordinate isometry preserves the measure. -/
theorem include_norm (v : Packet) : ‖includeTest v‖ = ‖v‖ := by
  have h := axis.measurePreserving
  have he : includeTest v = Lp.compMeasurePreserving _ h (embed v) := by
    refine Lp.ext ?_
    have h₁ := Lp.coeFn_compMeasurePreserving (embed v) h
    have h₂ := h.quasiMeasurePreserving.ae_eq_comp (embed_ae v)
    exact (inclusion_ae _).trans (h₁.trans h₂).symm
  change ‖includeTest v‖ = ‖embed v‖
  rw [he,Lp.norm_compMeasurePreserving]

/-- Compact smooth one-coordinate tests already have dense
range in the physical Hilbert space. -/
theorem include_dense : DenseRange includeTest := by
  have h : Dense {z : Hilbert 1 | ∃ f : Configuration 1 → ℂ, z =ᵐ[volume] f ∧
      HasCompactSupport f ∧ ContDiff ℝ ∞ f} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num)
  apply h.mono
  rintro z ⟨f,hf,hc,hs⟩
  let v := packet (f ∘ axis.symm) (hs.comp axis.symm.toContinuousLinearEquiv.contDiff)
    (hc.comp_homeomorph axis.symm.toHomeomorph)
  refine ⟨v,Lp.ext ?_⟩
  refine (inclusion_ae _).trans (EventuallyEq.trans ?_ hf.symm)
  exact Eventually.of_forall fun x => by
    change f (axis.symm (axis x)) = f x
    rw [axis.symm_apply_apply]

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
