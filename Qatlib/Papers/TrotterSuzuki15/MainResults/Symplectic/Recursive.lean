/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original integer segmentation for general quadratic combinations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

open SourceTermCount
variable {vs : List (Pair M → ℝ)} {C m t ε : ℝ}

/-- The paper's recursive Suzuki prescription for real
quadratic Hamiltonians with explicit coefficient and orbit-height
budgets. The result includes the rounding term and allows the
coefficient budget to be less than one. -/
theorem recursive_product (hl : 0 < vs.length) (hc : 0 < C) (hv : Bounded vs C)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (he : 0 < ε) (hr : ε ≤ C*m*t) (k : ℕ) :
    ∃ w, Schedule vs k C m t ε w ∧
      (w.length:ℝ) ≤ 10*eq5Bound (k+1) vs.length (4*C) (C*m) t ε +
        sourceMacroCount vs.length (k+1) := by
  obtain ⟨gs,X,γ,hg,hx,hi,hB⟩ := realization hc hv
  have hgs : gs.length = vs.length := by
    simpa only [terms,List.length_map] using congrArg List.length hg
  have hL : 0 < gs.length := hgs.symm ▸ hl
  have hN : Nonempty (Slot vs) := ⟨Sum.inr ⟨0,hl⟩⟩
  let w := steps gs k (segments vs k C m t ε) t
  have hs : Schedule vs k C m t ε w := by
    refine ⟨segments_pos _ (by exact_mod_cast hl) (by positivity) (by positivity) ht he hr,
      ⟨gs,hg,rfl⟩,steps_allowed hg _ _ _,?_,?_,?_⟩
    · rw [show w = steps gs k (segments vs k C m t ε) t from rfl,steps,List.length_map,
        execution_length,hgs]
    · rw [← hx]
      exact solves_unique ⟨_,X.generated,fun _ hu => hu.unique⟩
    intro U hu
    rw [← hx] at hu
    have hw := hi.uniform hu.back hB (by positivity) (by positivity) ht hL k he hr
    dsimp only at hw
    rw [hgs] at hw
    exact uniform_transfer hc.le hv hm hu hw
  refine ⟨w,hs,?_⟩
  rw [hs.paid]
  exact cost_rounded (by positivity) (by positivity) (by positivity) (by positivity) ht he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
