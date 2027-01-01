/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Quadratics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integration of a finite Lie presentation without a supplied sum group
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {γ : J → J → J → ℝ} {gs : List (Flow D)}


/-- Finite Lie data for (1) on a common inner product domain.
Only the active summands supply actual invariant groups. Neither
a group for the sum nor a derivative along its orbit is given. -/
structure Presentation (gs : List (Flow D)) (H : J → Operator D)
    (γ : J → J → J → ℝ) : Prop where
  /-- Each active group has one of the specified generators. -/
  active : ∀ g ∈ gs, ∃ i, g.gen = H i
  /-- Each family member is skew on the common domain. -/
  skew : ∀ i, Skew (H i)
  /-- The original real structure rows, with every bracket
  evaluated on the common domain. -/
  rows : ∀ i j, ad (H i) (H j) = ∑ a, γ i j a • H a

/-- The presentation gives the finite Lie closure required for
exact local synthesis. -/
theorem Presentation.family (h : Presentation gs H γ) : Family (hull H) := by
  refine family_of_span h.skew fun i j => ?_
  rw [h.rows]
  exact (hull H).sum_mem fun _ _ => (hull H).smul_mem _ (hull_mem H _)

/-- The active groups alone suffice for a sum group on the
original domain. A finite product of the active terms implements
it at every real time, with a constant depending on the data. -/
theorem Presentation.synthesis (h : Presentation gs H γ) :
    Timed {A | A ∈ gs.map Flow.gen} (gs.map Flow.gen).sum := by
  apply h.family.total
  intro g hg
  obtain ⟨i,hi⟩ := h.active g hg
  rw [hi]
  exact hull_mem H i

/-- A chosen sum flow obtained from the input data. -/
def Presentation.flow (h : Presentation gs H γ) : Flow D := h.synthesis.choose

/-- The strong generator of the constructed flow is the stated
sum, including repeated terms in list order. -/
theorem Presentation.total (h : Presentation gs H γ) :
    h.flow.gen = (gs.map Flow.gen).sum := h.synthesis.choose_spec.1

/-- All the invariant-domain hypotheses of the earlier
recursive theorem now follow from just the presentation. -/
theorem Presentation.invariant (h : Presentation gs H γ) :
    Invariant gs h.flow H γ := ⟨h.active,h.skew,h.rows,h.total⟩

open UniformSpace (Completion)

/-- The generated full-space evolution exists and is unique
among all groups having the prescribed derivative on the dense
domain, with no further invariance hypothesis on competitors. -/
theorem Presentation.unique (h : Presentation gs H γ) :
    ∃! U, Generated (gs.map Flow.gen).sum U := h.synthesis.physical.1

/-- Every physical realization of the sum agrees with the
domain trajectory used to compute the source maxima. -/
theorem Presentation.trajectory (h : Presentation gs H γ) {U : ℝ → Gate (Completion D)}
    (hu : Generated (gs.map Flow.gen).sum U) (v : D) (s : ℝ) :
    U s (v : Completion D) = (h.flow.act s v : Completion D) := by
  rw [← h.total] at hu
  exact hu.agrees v s

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
