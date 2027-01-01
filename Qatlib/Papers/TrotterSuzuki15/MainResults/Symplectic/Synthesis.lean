/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Timed
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.PulseCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integration and exact active-term synthesis for finite Lie families
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable {V : Submodule ℝ (Operator D)} {S : Set (Operator D)} {X : Operator D}

/-- Every element of the reachable algebra generates an actual
domain group and is a finite product of the allowed pulses,
with at most linear growth in the absolute duration. -/
theorem Family.synthesize (h : Family V) (hx : X ∈ reach S V) : Timed S X := by
  obtain ⟨J,inst,G,n,he,hw⟩ := h.select S
  obtain ⟨W,m,h₀,hd,hg⟩ := pulse_curve (h.reachable S) hx he hw
  exact timed_of_local h₀ hd hg

/-- Membership in a real subspace persists under summing a list,
including repeated terms and the empty list. -/
theorem sum_mem (xs : List (Operator D)) (h : ∀ X ∈ xs, X ∈ V) : xs.sum ∈ V := by
  induction xs with
  | nil => exact V.zero_mem
  | cons X xs ih =>
    exact V.add_mem (h X List.mem_cons_self)
      (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)))

/-- The active summands alone suffice to implement their sum.
Only their individual groups are assumed to exist. The ambient
Lie algebra supplies no free pulses. -/
theorem Family.sum (h : Family V) (xs : List (Operator D))
    (hx : ∀ X ∈ xs, X ∈ V) (hs : Available {X | X ∈ xs}) :
    Timed {X | X ∈ xs} xs.sum :=
  h.synthesize (sum_mem xs fun X hm => active_mem hs hm (hx X hm))

/-- For a supplied list of active groups, the sum flow need
not be stipulated. It is generated on the same invariant domain. -/
theorem Family.total (h : Family V) (gs : List (Flow D))
    (hg : ∀ g ∈ gs, g.gen ∈ V) :
    Timed {X | X ∈ gs.map Flow.gen} (gs.map Flow.gen).sum := by
  apply h.sum
  · intro X hx
    obtain ⟨g,hm,rfl⟩ := List.mem_map.mp hx
    exact hg g hm
  intro X hx
  obtain ⟨g,_,he⟩ := List.mem_map.mp hx
  exact ⟨g,he⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
