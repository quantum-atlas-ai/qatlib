/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Census
public import Mathlib.Data.Sym.Sym2

@[expose] public section

/-!
# The internal edges of the configurations in Eq. (31)

The description keeps the possible edge between the two tips of a
crossed square. It counts the full tetrahedron when that edge occurs.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- Original unordered edges supported on a given vertex set. -/
def internal (s : Finset V) := G.edgeFinset.filter fun e => e.toFinset ⊆ s

variable {G} {s : Finset V} {a b c d : V}

/-- Membership as adjacency and the two support tests. -/
theorem mem_internal : s(a,b) ∈ internal G s ↔ G.Adj a b ∧ a ∈ s ∧ b ∈ s := by
  simp [internal, Sym2.toFinset_mk_eq, Finset.insert_subset_iff]

/-- Restriction to three vertices of a triangle gives all its sides. -/
theorem internal_three (h : tri G a b c) :
    internal G {a,b,c} = {s(a,b),s(a,c),s(b,c)} := by
  apply Finset.Subset.antisymm
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_internal]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro ⟨he,hx,hy⟩
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
        first | exact (he.ne rfl).elim | simp
  · simp [Finset.insert_subset_iff, mem_internal, h.1,h.2.1,h.2.2]

/-- The two triangles share a single diagonal. All six unordered
pairs occur precisely when the missing side is present. -/
theorem internal_four (h : tri G a b c) (g : tri G a b d) :
    internal G {a,b,c,d} =
      if G.Adj c d then {s(c,d),s(a,b),s(a,c),s(a,d),s(b,c),s(b,d)}
      else {s(a,b),s(a,c),s(a,d),s(b,c),s(b,d)} := by
  apply Finset.Subset.antisymm
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_internal]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro ⟨he,hx,hy⟩
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
        first | exact (he.ne rfl).elim |
          (have hr := he.symm; split <;> first | contradiction | simp)
  · split
    · rename_i he
      simp [Finset.insert_subset_iff,mem_internal,h.1,h.2.1,h.2.2,g.2.1,g.2.2,he]
    · simp [Finset.insert_subset_iff,mem_internal,h.1,h.2.1,h.2.2,g.2.1,g.2.2]

variable {A : Type} [AddCommMonoid A]

/-- Sum a weight once over the three sides. -/
theorem three_sum (h : tri G a b c) (w : Sym2 V → A) :
    ∑ e ∈ internal G {a,b,c}, w e =
      w s(a,b) + (w s(a,c) + w s(b,c)) := by
  rw [internal_three h]
  simp [h.1.ne,h.2.1.ne,h.2.2.ne]

/-- Sum over five sides and the possible sixth edge, without
repeating the shared diagonal. -/
theorem four_sum (h : tri G a b c) (g : tri G a b d) (hn : c ≠ d) (w : Sym2 V → A) :
    ∑ e ∈ internal G {a,b,c,d}, w e =
      (if G.Adj c d then w s(c,d) else 0) +
        (w s(a,b) + (w s(a,c) + (w s(a,d) + (w s(b,c) + w s(b,d))))) := by
  rw [internal_four h g]
  by_cases he : G.Adj c d
  · simp [he,h.1.ne,h.2.1.ne,h.2.2.ne,g.2.1.ne,g.2.2.ne,hn,
      h.2.1.ne.symm,h.2.2.ne.symm,g.2.1.ne.symm,g.2.2.ne.symm]
  · simp [he,h.1.ne,h.2.1.ne,h.2.2.ne,g.2.1.ne,g.2.2.ne,hn]

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
