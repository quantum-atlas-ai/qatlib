/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Labeling

@[expose] public section

/-!
# Disjoint schedules for ring clauses

Use the position of an edge in a cyclic enumeration to color it.
Consecutive positions require different colors because they share
a vertex. Thus even cycles admit two colors and odd cycles need three.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph

variable {V K : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet]

/-- Same-color clauses have disjoint physical supports. -/
def separated (c : ↥G.edgeFinset → K) : Prop :=
  ∀ i j, c i = c j → i ≠ j →
    Disjoint ((Graph.instanceOf G).wires i) ((Graph.instanceOf G).wires j)

variable {G} {n : ℕ} (f : (cycleGraph (n+3)).Copy G)

omit [Fintype V] in
/-- A clause at position i acts on the two successive vertices
specified by the cyclic labeling. -/
theorem wires_clause (i : Fin (n+3)) :
    (Graph.instanceOf G).wires (clause f i) = {f.toHom i,f.toHom (i+1)} := by
  simp [Graph.instanceOf,clause,Sym2.toFinset_mk_eq]

variable [G.LocallyFinite] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
include hd hc

include f in
/-- Transfer a proper vertex coloring on the numbered cycle to
a legal grouping of the actual phase gates. -/
theorem transport_coloring (c : (cycleGraph (n+3)).Coloring K) :
    ∃ color : ↥G.edgeFinset → K, separated G color := by
  let e := Equiv.ofBijective (clause f) (clause_bijective f hd hc)
  refine ⟨fun i => c (e.symm i),?_⟩
  intro i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  simp only [Equiv.symm_apply_apply,ne_eq,e.injective.eq_iff]
  intro he hn
  change Disjoint ((Graph.instanceOf G).wires (clause f a))
    ((Graph.instanceOf G).wires (clause f b))
  rw [wires_clause,wires_clause,Finset.disjoint_left]
  have hna : a ≠ b+1 := fun h => c.valid (adj_iff.mpr (Or.inl h)) he
  have hnb : b ≠ a+1 := fun h => c.valid (adj_iff.mpr (Or.inr h)) he
  intro x hx hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with h|h <;> replace h := f.injective h
  · exact hn h
  · exact hna h
  · exact hnb h.symm
  · exact hn (add_right_cancel h)

/-- Two batches of disjoint phase gates on every even ring. -/
theorem two_colors (h : Even (Fintype.card V)) :
    ∃ c : ↥G.edgeFinset → Bool, separated G c := by
  obtain ⟨m,g,_,_,hm⟩ := cycle_exists hd hc
  exact transport_coloring g hd hc (cycleGraph.bicoloring_of_even _ (hm ▸ h))

/-- Three batches always suffice, including the closing edge of an odd cycle. -/
theorem three_colors : ∃ c : ↥G.edgeFinset → Fin 3, separated G c := by
  obtain ⟨m,g,_,_,_⟩ := cycle_exists hd hc
  exact transport_coloring g hd hc (cycleGraph.tricoloring _ (by omega))

/-- Every split of the odd cycle into two batches has an overlapping
pair of supports. This applies to the stated schedule of edge gates. -/
theorem no_two_colors (h : Odd (Fintype.card V)) :
    ¬ ∃ c : ↥G.edgeFinset → Bool, separated G c := by
  obtain ⟨m,g,_,_,hm⟩ := cycle_exists hd hc
  rintro ⟨c,hc⟩
  obtain ⟨i,hi⟩ := odd_obstruction (n := m) (hm ▸ h) (fun j => c (clause g j))
  have hn : i ≠ i+1 := (show (cycleGraph (m+3)).Adj i (i+1) from adj_iff.mpr (Or.inr rfl)).ne
  have hdis := hc _ _ hi ((clause_injective g).ne hn)
  rw [wires_clause,wires_clause] at hdis
  exact Finset.disjoint_left.mp hdis (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Finset.mem_insert_self _ _)

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
