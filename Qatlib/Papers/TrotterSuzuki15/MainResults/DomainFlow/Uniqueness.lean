/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.CompleteAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniqueness of the unitary extension from its invariant domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

open UniformSpace (Completion)

variable {g : Flow D} {U : ℝ → Gate (Completion D)}

/-- Compare with a second physical group having the same derivative
on the dense domain. The difference quotient of the relative
evolution at any time has norm equal to one at zero on another
domain vector, so its derivative vanishes. -/
theorem Generated.stationary (h : Generated g.gen U) (v : D) (t : ℝ) :
    HasDerivAt (fun s => U (-s) (g.act s v : Completion D)) 0 t := by
  let w := g.act t v
  have hd := (g.generated.origin w).sub (h.origin w)
  rw [sub_self,hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at hd
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hd hc] with s hs
  have hx : U (-t) (w : Completion D) = U (-(t+s)) (U s (w : Completion D)) := by
    rw [← h.add,show -(t+s)+s = -t by ring]
  change ‖U (-(t+s)) (g.act (t+s) v : Completion D) - U (-t) (w : Completion D) -
    s • (0 : Completion D)‖ ≤ _
  rw [hx,smul_zero,sub_zero,← map_sub,LinearIsometryEquiv.norm_map,add_comm t,g.add]
  simpa only [Pi.sub_apply,zero_add,extend_coe,g.zero,h.zero,sub_self,smul_zero,sub_zero]
    using hs

/-- Any other physical group with the same generator on the domain
coincides there, without requiring that other group to preserve it. -/
theorem Generated.agrees (h : Generated g.gen U) (v : D) (s : ℝ) :
    U s (v : Completion D) = (g.act s v : Completion D) := by
  have hh := is_const_of_deriv_eq_zero (fun t => (h.stationary v t).differentiableAt)
    (fun t => (h.stationary v t).deriv) 0 s
  rw [neg_zero,g.zero,h.zero] at hh
  exact (congrArg (U s) hh).trans (by rw [← h.add,add_neg_cancel,h.zero])

/-- On the completed space, the dense domain and its invariant
flow determine a unique real-time unitary group. -/
theorem Generated.unique (h : Generated g.gen U) :
    U = fun s => extend (g.act s) := by
  funext s
  have he : (fun z => U s z) = fun z => extend (g.act s) z := by
    refine Completion.ext (U s).continuous (extend (g.act s)).continuous fun v => ?_
    rw [extend_coe,h.agrees]
  exact LinearIsometryEquiv.ext (congrFun he)

/-- Existence and uniqueness of the physical extension, with
strong continuity supplied on the entire completion. -/
theorem Flow.physical (g : Flow D) :
    ∃! U : ℝ → Gate (Completion D), Generated g.gen U ∧
      ∀ v, Continuous (fun t => U t v) :=
  ⟨fun t => extend (g.act t),⟨g.generated,g.generated.continuous⟩,fun _ h => h.1.unique⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
