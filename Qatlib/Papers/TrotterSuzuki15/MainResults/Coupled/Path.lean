/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Combine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong derivatives of time-dependent products with moving inputs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- A particular value of a strongly differentiable unitary path
has the specified infinitesimal generator on the output side. -/
def Along (W : ℝ → Gate D) (s : ℝ) (A : Operator D) :=
  ∀ v : D, HasDerivAt (fun t => W t v) (A (W s v)) s

variable {W V : ℝ → Gate D} {A B C : Operator D} {s : ℝ}

/-- Strong differentiation at one time allows a simultaneously
varying input to pass to its limit by the uniform isometry bound. -/
theorem Along.variable (h : Along W s A) {ι : Type} {l : Filter ι}
    {f : ι → ℝ} {v : ι → D} {x : D} (hf : Tendsto f l (𝓝 s))
    (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => W (f i) (v i)) l (𝓝 (W s x)) := by
  have hu : Tendsto (fun i => W (f i) (v i) - W (f i) x) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub,LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hv
  have hw : Tendsto (fun i => W (f i) x) l (𝓝 (W s x)) :=
    (h x).continuousAt.tendsto.comp hf
  simpa only [sub_add_cancel,zero_add] using hu.add hw

/-- The product rule for arbitrary isometric paths with strong
derivatives on all vectors of the common domain. -/
theorem Along.mul (h : Along W s A) (k : Along V s B)
    (he : ∀ v, W s (B v) = C (W s v)) : Along (fun t => W t * V t) s (A+C) := by
  intro v
  have hr (t a : ℝ) (x : D) : W t (a • x) = (a:ℝ) • W t x :=
    map_smul ((W t).toLinearEquiv.toLinearMap.restrictScalars ℝ) a x
  have hs : Tendsto (fun u : ℝ => s+u) (𝓝[≠] 0) (𝓝 s) := by
    have hc : ContinuousAt (fun u : ℝ => s+u) 0 := by fun_prop
    simpa only [add_zero] using tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℝ)}ᶜ) hc.tendsto
  have hx := h.variable hs (hasDerivAt_iff_tendsto_slope_zero.mp (k v))
  have hy := hasDerivAt_iff_tendsto_slope_zero.mp (h (V s v))
  change HasDerivAt (fun t => W t (V t v)) ((A+C) (W s (V s v))) s
  rw [hasDerivAt_iff_tendsto_slope_zero,LinearMap.add_apply,← he,add_comm]
  refine (hx.add hy).congr' (Eventually.of_forall fun u => ?_)
  rw [hr,map_sub,← smul_add,sub_add_sub_cancel]

/-- A differentiable duration produces the expected scalar
multiple of the pulse generator. -/
theorem pulse_along (g : Flow D) {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d s) :
    Along (fun t => g.act (f t)) s (d • g.gen) := by
  intro v
  rw [LinearMap.smul_apply,g.commutes]
  exact (g.velocity v (f s)).scomp s hd

/-- Convenient product rule when the left factor is one
time-dependent pulse. -/
theorem pulse_product (g : Flow D) {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d s)
    (h : Along V s B) : Along (fun t => g.act (f t) * V t) s
      (d • g.gen + conjugate g (f s) B) :=
  (pulse_along g hd).mul h (carry g (f s) B)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
