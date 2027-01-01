/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Family
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Lie algebra reachable using only the specified pulse set
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- Directions inside the ambient algebra with a uniform pulse
bound for all real durations. Both changes of frame are counted. -/
def directions (S : Set (Operator D)) (V : Submodule ℝ (Operator D)) :=
  {X | X ∈ V ∧ ∃ n, Builds S n X}

/-- Real span of uniformly implementable directions. A sum need
not itself have a time-independent implementation. -/
def reach (S : Set (Operator D)) (V : Submodule ℝ (Operator D)) :=
  Submodule.span ℝ (directions S V)

variable {V : Submodule ℝ (Operator D)} {S : Set (Operator D)} {X Y : Operator D}

/-- The entire span lies in the prescribed ambient algebra. -/
theorem reach_le (S : Set (Operator D)) (V : Submodule ℝ (Operator D)) : reach S V ≤ V :=
  Submodule.span_le.mpr fun _ hx => hx.1

/-- Every available summand in the ambient algebra is in the
span, at a cost of just one pulse. -/
theorem active_mem (hs : Available S) (hx : X ∈ S) (hv : X ∈ V) :
    X ∈ reach S V :=
  Submodule.subset_span (s := directions S V) ⟨hv,1,hs.unit hx⟩

/-- Conjugating by a uniformly implementable direction yields
another uniformly implementable direction. Its tangent therefore
lies in their real span. -/
theorem Family.bracket_mem (h : Family V) (hx : X ∈ directions S V)
    (hy : Y ∈ directions S V) : ad X Y ∈ reach S V := by
  obtain ⟨hx,m,g,rfl,hg⟩ := hx
  obtain ⟨hy,n,hh⟩ := hy
  apply h.tangent hx hy
  intro t
  exact Submodule.subset_span (s := directions S V)
    ⟨h.conjugate_mem hx hy t,m+n+m,hh.frame (hg t) (carry g t Y)⟩

/-- The span of the bounded-cost directions is a finite Lie
subalgebra, with no extra regularity assumption on the generators. -/
theorem Family.reachable (h : Family V) (S : Set (Operator D)) : Family (reach S V) := by
  have : FiniteDimensional ℝ V := V.fg_iff_finiteDimensional.mp h.finite
  exact ⟨(reach S V).fg_iff_finiteDimensional.mpr
    (Submodule.finiteDimensional_of_le (reach_le S V)),
    fun X hx => h.skew X (reach_le S V hx),fun _ hx _ hy =>
      bracket_span (fun _ ha _ hb => h.bracket_mem ha hb) hx hy⟩

/-- A finite spanning family of groups implementable at uniform
cost. The selected directions need not be linearly independent. -/
theorem Family.select (h : Family V) (S : Set (Operator D)) :
    ∃ (J : Type) (_ : Fintype J) (G : J → Flow D) (n : J → ℕ),
      hull (fun i => (G i).gen) = reach S V ∧
      ∀ i t, Written S (n i) ((G i).act t) := by
  classical
  obtain ⟨T,ht,he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) (directions S V)).mp
      (h.reachable S).finite
  have chosen (i : T) := (ht i.property).2
  choose n G hg hw using chosen
  refine ⟨T,inferInstance,G,n,?_,hw⟩
  have hr : Set.range (fun i : T => (G i).gen) = (T : Set (Operator D)) := by
    ext X
    constructor
    · rintro ⟨i,rfl⟩
      change (G i).gen ∈ (T : Set (Operator D))
      rw [hg]
      exact i.property
    exact fun hx => ⟨⟨X,hx⟩,hg _⟩
  rw [hull,hr]
  exact he.symm

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
