/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Ports
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Repeating the two tracks

A forward step out of a last position enters the next cell.
Together with its inverse and the matching this gives three
distinct neighbors at every vertex.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open SimpleGraph

/-- A graph with m+1 cells, each with thirty vertices. -/
abbrev Vertex (m : ℕ) := Fin (m+1) × Local

variable {m : ℕ}

/-- Forward along the track. -/
def next (x : Vertex m) : Vertex m :=
  (if x.2.2 = 14 then x.1+1 else x.1,move x.2 0)

/-- Backward along the track. -/
def previous (x : Vertex m) : Vertex m :=
  (if x.2.2 = 0 then x.1-1 else x.1,move x.2 1)

/-- One of the three actual neighbors. -/
def neighbor (x : Vertex m) (d : Fin 3) : Vertex m :=
  if d = 0 then next x else if d = 1 then previous x else (x.1,mate x.2)

/-- The projection to one cell preserves the three direction labels. -/
theorem project (x : Vertex m) (d : Fin 3) : (neighbor x d).2 = move x.2 d := by
  fin_cases d <;> rfl

private theorem back_forward (x : Vertex m) : previous (next x) = x := by
  have he : ∀ i : Fin 15, i+1 = 0 ↔ i = 14 := by decide
  rcases x with ⟨j,s,i⟩
  simp [previous,next,move,he]
  split <;> simp_all

private theorem forward_back (x : Vertex m) : next (previous x) = x := by
  have he : ∀ i : Fin 15, i-1 = 14 ↔ i = 0 := by decide
  rcases x with ⟨j,s,i⟩
  simp [previous,next,move,he]
  split <;> simp_all

/-- The connected cubic family used for the asymptotic comparison. -/
def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj x y := ∃ d, neighbor x d = y
  symm := by
    constructor
    rintro x _ ⟨d,rfl⟩
    fin_cases d
    · exact ⟨1,back_forward x⟩
    · exact ⟨0,forward_back x⟩
    · exact ⟨2,Prod.ext rfl (elementary.1 _)⟩
  loopless := by
    constructor
    rintro x ⟨d,h⟩
    exact elementary.2.1 x.2 d ((project x d).symm.trans (congrArg Prod.snd h))

instance graphAdj (m : ℕ) : DecidableRel (graph m).Adj :=
  fun x y => inferInstanceAs (Decidable (∃ d, neighbor x d = y))

/-- The neighbors are distinct even after forgetting the cell index. -/
theorem injective_neighbors (x : Vertex m) :
    Function.Injective (neighbor x) := by
  intro i j he
  apply elementary.2.2 x.2
  rw [← project,← project,he]

/-- No nonbacktracking pair of consecutive edges collapses to a
backtrack when projected to one cell. -/
theorem projected_ne {x y z : Vertex m}
    (hxy : (graph m).Adj x y) (hyz : (graph m).Adj y z) (h : x ≠ z) : x.2 ≠ z.2 := by
  obtain ⟨i,rfl⟩ := hxy.symm
  obtain ⟨j,rfl⟩ := hyz
  intro he
  rw [project,project] at he
  exact h (congrArg (neighbor y) (elementary.2.2 _ _ _ he))

/-- There are exactly three neighbors in every ring cell. -/
theorem regular (m : ℕ) : (graph m).IsRegularOfDegree 3 := by
  intro x
  have he : (graph m).neighborFinset x = Finset.univ.image (neighbor x) := by
    ext y
    rw [mem_neighborFinset,Finset.mem_image]
    simp only [Finset.mem_univ,true_and]
    rfl
  rw [← card_neighborFinset_eq_degree,he,Finset.card_image_of_injective _ (injective_neighbors x),
    Finset.card_univ,Fintype.card_fin]

/-- The number of vertices grows linearly in the number of cells. -/
theorem order (m : ℕ) : Fintype.card (Vertex m) = (m+1)*30 := by
  simp [Vertex,Local]

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
