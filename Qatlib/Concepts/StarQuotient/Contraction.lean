/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Quotients by disjoint stars

For a fixed choice of centers, a star assignment sends each noncenter with an available
center neighbor to one such neighbor. Other vertices are fixed. Edges retain their
identities under projection, so parallel edges retain their multiplicity. A vertex cut
whose shore is constant on these stars descends with its cut capacity intact.
-/

open scoped BigOperators

namespace Qatlib.Concepts.StarQuotient.Contraction

variable {V : Type*}

/-- The deterministic choice in Technique 2.1 of [ApersEtAl22] after fixing the centers. -/
structure Assignment (G : SimpleGraph V) where
  centers : Finset V
  representative : V → V
  fix_center : ∀ v ∈ centers, representative v = v
  assign_outside : ∀ v ∉ centers,
    (representative v ∈ centers ∧ G.Adj v (representative v)) ∨
      (representative v = v ∧ ∀ c ∈ centers, ¬G.Adj v c)

variable {G : SimpleGraph V}

/-- Applying the representative map twice is the same as applying it once. -/
theorem Assignment.representative_idem (a : Assignment G) (v : V) :
    a.representative (a.representative v) = a.representative v := by
  by_cases hv : v ∈ a.centers
  · exact congrArg a.representative (a.fix_center v hv)
  · rcases a.assign_outside v hv with ⟨hc, _⟩ | ⟨h, _⟩
    · exact a.fix_center _ hc
    · exact congrArg a.representative h

/-- One representative per star, isolated noncenters included. -/
abbrev Assignment.Supervertex (a : Assignment G) : Type _ :=
  {v : V // a.representative v = v}

/-- Map a vertex to its contracted supervertex. -/
def Assignment.project (a : Assignment G) (v : V) : a.Supervertex :=
  ⟨a.representative v, a.representative_idem v⟩

/-- A fixed vertex projects to itself. -/
theorem Assignment.project_val (a : Assignment G) (v : a.Supervertex) :
    a.project v.val = v := Subtype.ext v.property

/-- Each supervertex is attained by the projection. -/
theorem Assignment.project_surjective (a : Assignment G) : Function.Surjective a.project :=
  fun v => ⟨v.val, a.project_val v⟩

/-- A noncenter has no edge to any center. -/
def Assignment.Unattached (a : Assignment G) (v : V) : Prop :=
  v ∉ a.centers ∧ ∀ c ∈ a.centers, ¬G.Adj v c

/-- Supervertices are exactly the centers and the unattached noncenters. -/
theorem Assignment.fixed_iff (a : Assignment G) (v : V) :
    a.representative v = v ↔ v ∈ a.centers ∨ a.Unattached v := by
  by_cases hv : v ∈ a.centers
  · simp [hv, a.fix_center v hv]
  · rcases a.assign_outside v hv with ⟨hc, ha⟩ | ⟨h, hn⟩
    · have hne : a.representative v ≠ v := fun he => hv (he ▸ hc)
      simp only [hne, hv, false_or, false_iff]
      exact fun h => h.2 _ hc ha
    · simpa [h, hv, Assignment.Unattached] using hn

/-- A shore determines a nontrivial cut when both Boolean labels occur. -/
def NontrivialShore (shore : V → Bool) : Prop := Function.Surjective shore

/-- Each indexed edge contributes its capacity exactly when its endpoints have opposite labels. -/
def cutValue {E : Type*} [Fintype E] (source target : E → V) (weight : E → ℕ)
    (shore : V → Bool) : ℕ :=
  ∑ e, if shore (source e) = shore (target e) then 0 else weight e

/-- A shore survives a star contraction when each selected edge stays within one side. -/
def Assignment.Survives (a : Assignment G) (shore : V → Bool) : Prop :=
  ∀ v, shore (a.representative v) = shore v

/-- Cutting the projected edges is equivalent to cutting the original graph on the pullback. -/
theorem Assignment.cutValue_project {E : Type*} [Fintype E] (a : Assignment G)
    (source target : E → V) (weight : E → ℕ) (shore : a.Supervertex → Bool) :
    cutValue (a.project ∘ source) (a.project ∘ target) weight shore =
      cutValue source target weight (shore ∘ a.project) := rfl

/-- A surviving shore descends to a cut of the same capacity on the quotient. -/
theorem Assignment.cutValue_survives {E : Type*} [Fintype E] (a : Assignment G)
    (source target : E → V) (weight : E → ℕ) (shore : V → Bool) (h : a.Survives shore) :
    cutValue (a.project ∘ source) (a.project ∘ target) weight (shore ∘ Subtype.val) =
      cutValue source target weight shore := by
  rw [a.cutValue_project]
  congr 1
  funext v
  exact h v

end Qatlib.Concepts.StarQuotient.Contraction
