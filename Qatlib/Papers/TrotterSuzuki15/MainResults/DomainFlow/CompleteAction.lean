/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Flow
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical unitary groups on the completion of the invariant domain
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

/-- A domain gate determines a surjective linear isometry of the
completion, since its inverse extends at the same time. -/
def extend (U : Gate D) : Gate (Completion D) := by
  apply LinearIsometryEquiv.ofSurjective U.toLinearIsometry.completion
  intro z
  refine ⟨U.symm.toLinearIsometry.completion z,?_⟩
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (U.toLinearIsometry.completion.continuous.comp
      U.symm.toLinearIsometry.completion.continuous) continuous_id
  | ih v =>
    rw [LinearIsometry.completion_apply_coe,LinearIsometry.completion_apply_coe]
    exact congrArg ((↑) : D → Completion D) (U.apply_symm_apply v)

/-- Each extended pulse agrees exactly with the original action on
the common domain. -/
theorem extend_coe (U : Gate D) (v : D) :
    extend U (v : Completion D) = (U v : Completion D) :=
  LinearIsometry.completion_apply_coe U.toLinearIsometry v

/-- A one-parameter group on the full space generated on the
specified dense domain. No condition on the orbit of a vector
outside that domain is imposed beyond the group law and isometry. -/
structure Generated (A : Operator D) (U : ℝ → Gate (Completion D)) : Prop where
  /-- The zero action is the identity. -/
  zero : ∀ z, U 0 z = z
  /-- The actions form a group. -/
  add : ∀ t u z, U (t+u) z = U t (U u z)
  /-- On the dense domain the generator of the pulse is A. -/
  origin : ∀ v : D, HasDerivAt (fun t => U t (v : Completion D)) (A v : Completion D) 0

/-- The ambient extension has the prescribed infinitesimal action
on the common domain. -/
theorem Flow.generated (g : Flow D) : Generated g.gen (fun t => extend (g.act t)) where
  zero := by
    intro z
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (extend (g.act 0)).continuous continuous_id
    | ih v => rw [extend_coe,g.zero]
  add := by
    intro t u z
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq (extend (g.act (t+u))).continuous
        ((extend (g.act t)).continuous.comp (extend (g.act u)).continuous)
    | ih v => rw [extend_coe,extend_coe,extend_coe,g.add]
  origin := by
    intro v
    simp only [extend_coe]
    exact (Completion.toComplL : D →L[ℝ] Completion D).hasFDerivAt.comp_hasDerivAt _
      (g.origin v)

variable {A : Operator D} {U : ℝ → Gate (Completion D)}

/-- Continuity on every domain vector follows by translation from
the single defining derivative. -/
theorem Generated.on_domain (h : Generated A U) (v : D) :
    Continuous (fun t => U t (v : Completion D)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => s-t) := by fun_prop
    simpa only [sub_self] using (hc.continuousAt (x := t)).tendsto
  have hh := ((U t).continuous.continuousAt.tendsto).comp
    ((h.origin v).continuousAt.tendsto.comp hs)
  simpa only [Function.comp_def,← h.add,h.zero,add_sub_cancel] using! hh

/-- The extended unitary group is strongly continuous on every
vector by density and isometry. -/
theorem Generated.continuous (h : Generated A U) (z : Completion D) :
    Continuous (fun t => U t z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨v,hv⟩ := Completion.denseRange_coe.exists_dist_lt z (show 0 < ε/3 by positivity)
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp
    ((h.on_domain v).continuousAt (x := t)) (ε/3) (by positivity)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  have hx := hg hs
  have h1 := dist_triangle (U s z) (U s (v : Completion D)) (U t z)
  have h2 := dist_triangle (U s (v : Completion D)) (U t (v : Completion D)) (U t z)
  rw [LinearIsometryEquiv.dist_map] at h1 h2
  rw [dist_comm (v : Completion D)] at h2
  change dist z (v : Completion D) < ε/3 at hv
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
