/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiation of an isometric group on varying inputs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Strong continuity and isometry permit the input and the
duration to vary in the same limit. -/
theorem Flow.variable {ι : Type} {l : Filter ι} (g : Flow D) {t : ℝ} {v : D}
    {s : ι → ℝ} {x : ι → D}
    (ht : Tendsto s l (𝓝 t)) (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun i => g.act (s i) (x i)) l (𝓝 (g.act t v)) := by
  have h : Tendsto (fun i => g.act (s i) (x i) - g.act (s i) v) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub,LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hx
  have hc : Tendsto (fun i => g.act (s i) v) l (𝓝 (g.act t v)) :=
    (g.velocity v t).continuousAt.tendsto.comp ht
  simpa only [sub_add_cancel,zero_add] using h.add hc

/-- Product rule on the common domain, derived from strong
differentiability. Operator-norm differentiability is unnecessary. -/
theorem Flow.moving (g : Flow D) {f : ℝ → D} {t : ℝ} {w : D}
    (h : HasDerivAt f w t) :
    HasDerivAt (fun u => g.act u (f u)) (g.act t (w + g.gen (f t))) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero,map_add]
  have ht : Tendsto (fun s : ℝ => t+s) (𝓝[≠] 0) (𝓝 t) :=
    by
      have hc : ContinuousAt (fun s : ℝ => t+s) 0 := by fun_prop
      simpa only [add_zero] using tendsto_nhdsWithin_of_tendsto_nhds
        (s := {(0:ℝ)}ᶜ) hc.tendsto
  have hx := g.variable ht (hasDerivAt_iff_tendsto_slope_zero.mp h)
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (g.velocity (f t) t)
  refine (hx.add hd).congr' (Eventually.of_forall fun s => ?_)
  rw [g.real_smul,map_sub,← smul_add,sub_add_sub_cancel]

/-- Product rule for applying the inverse group to a moving input. -/
theorem Flow.inverse_moving (g : Flow D) {f : ℝ → D} {t : ℝ} {w : D}
    (h : HasDerivAt f w t) :
    HasDerivAt (fun u => g.act (-u) (f u)) (g.act (-t) (w - g.gen (f t))) t := by
  simpa only [Flow.scale,neg_one_mul,LinearMap.neg_apply,neg_one_smul,sub_eq_add_neg]
    using (g.scale (-1)).moving h

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
