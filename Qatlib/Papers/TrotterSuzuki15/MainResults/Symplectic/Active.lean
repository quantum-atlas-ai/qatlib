/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Generation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Active sets containing arbitrary linear combinations of quadratic generators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}

variable {X : Operator D}

/-- First integrate each proposed summand using the earlier
primitive gates. These constructions certify domain invariance
and do not enter the count for the specified active list. -/
theorem integrate (h : Canonical x p) (u : Available (primitive x p))
    (hx : X ∈ quadratics x p) : Timed (primitive x p) X := by
  rw [← generates h u] at hx
  exact (quadratic_family h).synthesize hx

/-- Every direction in the real quadratic Lie algebra acts by a
one-parameter group with the prescribed strong generator. -/
theorem available (h : Canonical x p) (u : Available (primitive x p)) :
    Available {Y | Y ∈ quadratics x p} := by
  intro Y hy
  obtain ⟨g,hg,_⟩ := integrate h u hy
  exact ⟨g,hg⟩

/-- Exact product in the specified directions alone, with no
need to include a separate pulse for each pure monomial inside
a chosen summand. -/
theorem active (h : Canonical x p) (u : Available (primitive x p))
    (xs : List (Operator D)) (hx : ∀ X ∈ xs, X ∈ quadratics x p) :
    Timed {X | X ∈ xs} xs.sum :=
  (quadratic_family h).sum xs hx (fun X hm => available h u X (hx X hm))

/-- A literal real coefficient array for a single summand in the
chosen decomposition. Symmetric arrays are allowed, and no
symmetry condition is needed on redundant coordinates. -/
def combination (x p : Fin M → Operator D) (v : Pair M → ℝ) : Operator D :=
  ∑ a : Pair M, v a • quadratic x p a.1 a.2

/-- The coefficient-array and real-span descriptions coincide. -/
theorem combination_iff (x p : Fin M → Operator D) (X : Operator D) :
    X ∈ quadratics x p ↔ ∃ v, combination x p v = X := by
  let H := fun a : Pair M => quadratic x p a.1 a.2
  constructor
  · exact fun hx => represented (H := H) hx
  rintro ⟨v,rfl⟩
  exact decode_mem H v

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
