/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Coordinates
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local solution of the duration equations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


variable {J : Type} [Fintype J]

/-- Local duration coordinates with a prescribed, constant
output-side velocity. Picard–Lindelöf applies in real coefficient
space alone, including when the original domain is incomplete. -/
theorem velocity_curve (B : Vector J → Vector J →L[ℝ] Vector J) (hb : B 0 = 1)
    (hc : ContDiff ℝ 1 B) (x : Vector J) :
    ∃ a : ℝ → Vector J, a 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∃ d, HasDerivAt a d t ∧ B (a t) d = x := by
  have hi : (B 0).IsInvertible := by
    rw [hb]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let f := fun y => (B y).inverse x
  have hd : ContDiffAt ℝ 1 f 0 :=
    (hi.contDiffAt_map_inverse.comp 0 hc.contDiffAt).clm_apply contDiffAt_const
  obtain ⟨a,ha,ε,hε,he⟩ :=
    hd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h₀ : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith,by linarith⟩
  have hn : Tendsto (fun t => B (a t)) (𝓝 0) (𝓝 (B 0)) := by
    have h := (he 0 h₀).continuousAt.tendsto
    rw [ha] at h
    exact hc.continuous.continuousAt.tendsto.comp h
  refine ⟨a,ha,?_⟩
  filter_upwards [Ioo_mem_nhds h₀.1 h₀.2,hn.eventually hi.eventually_nhds] with t ht hm
  exact ⟨_,he _ ht,hm.self_apply_inverse x⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
