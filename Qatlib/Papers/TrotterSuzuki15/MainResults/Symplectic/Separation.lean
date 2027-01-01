/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed target with nonzero displacement and finite trajectory height
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Rotation
open Schrodinger
open scoped ContDiff

/-- The physical target group is uniquely determined by its
infinitesimal cross potential on Schwartz functions. -/
theorem target_exists : ∃! U, Solves cross U := by
  obtain ⟨g,hg⟩ := physical_groups 2 cross cross_mem
  rw [← hg]
  exact solves_unique ⟨_,g.generated,fun _ hu => hu.unique⟩

/-- A nonzero derivative forces a nonzero displacement at some
positive duration. The time depends only on the fixed target
and the normalized state. -/
theorem moves {U : ℝ → Gate (Hilbert 2)} (hu : Solves cross U) :
    ∃ t : ℝ, 0 < t ∧ 0 < dist (U t (inclusion 2 state)) (inclusion 2 state) := by
  let v := inclusion 2 state
  by_contra! h
  have hp (t : ℝ) (ht : 0 < t) : U t v = v := dist_le_zero.mp (h t ht)
  have hf (t : ℝ) : U t v = v := by
    rcases lt_trichotomy t 0 with hn|rfl|ht
    · have hx := congrArg (U t) (hp (-t) (by linarith))
      rw [← hu.2.1,add_neg_cancel,hu.1] at hx
      exact hx.symm
    · exact hu.1 v
    exact hp t ht
  have hd : HasDerivAt (fun t => U t v) (inclusion 2 (cross state)) 0 := hu.2.2 state
  rw [show (fun t => U t v) = (fun _ => v) from funext hf] at hd
  have he := hd.unique (hasDerivAt_const 0 v)
  exact cross_state (Schrodinger.injective 2 (by rw [he,map_zero]))

/-- A fixed finite height bound on the entire actual trajectory
can be chosen independently of the two-summand decomposition. -/
theorem fixed_height {U : ℝ → Gate (Hilbert 2)} (hu : Solves cross U) (t : ℝ) :
    ∃ m : ℝ, 1 ≤ m ∧ inclusion 2 state ∈ heightClass U t m := by
  obtain ⟨g,hg⟩ := physical_groups 2 cross cross_mem
  have hs : Stable g (monomial 2) :=
    (physical_family 2).stable (by rw [hg];exact cross_mem) rfl
  have hc (a) := hs.continuous a state
  let m := height (monomial 2) (fun s => g.act s state) t
  refine ⟨max 1 m,le_max_left _ _,subset_closure ⟨state,rfl,fun s ht => ?_⟩⟩
  rw [← hg] at hu
  exact ⟨g.act s state,(orbit_agrees hu state s).symm,
    fun a => (height_bound hc ht a).trans (le_max_right _ _)⟩

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
