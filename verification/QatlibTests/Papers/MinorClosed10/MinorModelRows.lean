/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MinorClosed10.MainResults.Model.PaperObjects

@[expose] public section


/-! # Actual old minor-model boundary diagnostics

Fixed source: Childs--Kothari, arXiv:1011.1443v2. These checks concern
historical model definitions, not counterexamples to the paper's graph
theorems. The full-partition minor model cannot delete every vertex.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QatlibTests.Papers.MinorClosed10.MinorModelRows
open Qatlib.Papers.MinorClosed10.MainResults

/-- The actual property of having a nonempty vertex type, independently of graph edges. -/
def nonemptyProp : GraphProperty := fun V _ _ _ => Nonempty V

/-- Under the old full-partition model, every minor of a nonempty graph remains nonempty. -/
theorem nonemptyClosed : MinorClosed nonemptyProp := by
  intro m n H G hG hM
  obtain ⟨v⟩ := hG
  obtain ⟨f, _⟩ := hM
  exact ⟨f v⟩

/-- A topological minor of the actual empty graph embeds into every graph. -/
theorem topoEmpty {m : ℕ} (H : SimpleGraph (Fin m))
    (hH : ContainsTopologicalMinor H (⊥ : SimpleGraph (Fin 0)))
    {W : Type} (G : SimpleGraph W) : ContainsTopologicalMinor H G := by
  obtain ⟨e, _, _, _⟩ := hH
  let j : Fin m ↪ W := ⟨fun i => Fin.elim0 (e i), fun i => Fin.elim0 (e i)⟩
  refine ⟨j, (fun a _ _ => Fin.elim0 (e a)), ?_, ?_⟩
  · intro a
    exact Fin.elim0 (e a)
  · intro a
    exact Fin.elim0 (e a)

/-- The actual nonempty-vertex property cannot be described by forbidden topological minors. -/
theorem nonemptyNotFor : ¬DescribedByForbiddenTopologicalMinors nonemptyProp := by
  rintro ⟨F, hF⟩
  have hzero : ¬nonemptyProp (Fin 0) (⊥ : SimpleGraph (Fin 0)) := by
    rintro ⟨i⟩
    exact Fin.elim0 i
  have hex : ∃ f ∈ F, ContainsTopologicalMinor f.2 (⊥ : SimpleGraph (Fin 0)) := by
    by_contra h
    apply hzero
    apply (hF (Fin 0) ⊥).mpr
    intro f hf htop
    exact h ⟨f, hf, htop⟩
  obtain ⟨f, hf, htop⟩ := hex
  have hone : nonemptyProp (Fin 1) (⊥ : SimpleGraph (Fin 1)) := ⟨0⟩
  exact ((hF (Fin 1) ⊥).mp hone f hf) (topoEmpty f.2 htop ⊥)

/-- The entire old Corollary2.1 target fails for its actual full-partition minor model. -/
theorem source21False : ¬(∀ P : GraphProperty, MinorClosed P →
    DescribedByForbiddenTopologicalMinors P) := by
  intro h
  exact nonemptyNotFor (h nonemptyProp nonemptyClosed)

end QatlibTests.Papers.MinorClosed10.MinorModelRows
