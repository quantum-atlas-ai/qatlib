/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Types
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Summing the local classifications over the actual edge set

The union of the internal edge sets includes every edge on a
triangle. The remaining edges have no common neighbors. These
facts permit one pass over disjoint configurations.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet]

/-- All internal edges, without multiplicity. -/
def covered := (pieces G).biUnion (internal G)

/-- The internal edges form a subset of the original edge set. -/
theorem covered_subset : covered G ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp hs).1

variable {G} [G.LocallyFinite] {e : Sym2 V}

/-- Edges not collected on a support have no common neighbors. -/
theorem outside_count (he : e ∈ G.edgeFinset) (ho : e ∉ covered G) :
    commonCount G e = 0 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [commonCount_mk, Finset.card_eq_zero]
    by_contra hn
    obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    rw [Finset.mem_inter,mem_neighborFinset,mem_neighborFinset] at hc
    have hab : G.Adj a b := by simpa using he
    obtain ⟨s,hs,hsub⟩ := piece_of_triangle (show tri G a b c from ⟨hab,hc⟩)
    exact ho (Finset.mem_biUnion.mpr ⟨s,(mem_pieces G).mpr hs,
      mem_internal.mpr ⟨hab, hsub (by simp), hsub (by simp)⟩⟩)

variable (hd : G.IsRegularOfDegree 3)
include hd

/-- Internal edge sets of the different supports are disjoint. -/
theorem internal_disjoint :
    (↑(pieces G) : Set (Finset V)).PairwiseDisjoint (internal G) := by
  intro s hs t ht hne
  have hdj := pieces_disjoint G hd hs ht hne
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [mem_internal, mem_internal]
    exact fun he hf => Finset.disjoint_left.mp hdj he.2.1 hf.2.1

/-- Sum a common-neighbor weight that vanishes on the uncollected edges. -/
theorem sum_zero {A : Type} [AddCommMonoid A] (f : ℕ → A) (h : f 0 = 0) :
    ∑ e ∈ G.edgeFinset, f (commonCount G e) =
      T G • (3 • f 1) + S G • (f 2 + 4 • f 1) + K G • (6 • f 2) := by
  rw [← Finset.sum_subset (covered_subset G)
    (f := fun e => f (commonCount G e))
    (fun e he ho => by rw [outside_count he ho,h])]
  rw [covered,Finset.sum_biUnion (internal_disjoint hd),← shape_sum]
  exact Finset.sum_congr rfl fun _ hs => ((mem_pieces G).mp hs).weights hd f

/-- Exactly one four-vertex neighborhood per crossed square and
six per complete component. -/
theorem four_count :
    (G.edgeFinset.filter fun e => commonCount G e = 2).card = S G + 6*K G := by
  have he := sum_zero hd (fun n => if n = 2 then (1:ℕ) else 0) (by decide)
  simp only [Finset.sum_boole, Nat.cast_id, smul_eq_mul] at he
  norm_num at he
  omega

/-- Four five-vertex neighborhoods per crossed square and three
per isolated triangle, as in Eq. (32). -/
theorem five_count :
    (G.edgeFinset.filter fun e => commonCount G e = 1).card = 4*S G + 3*T G := by
  have he := sum_zero hd (fun n => if n = 1 then (1:ℕ) else 0) (by decide)
  simp only [Finset.sum_boole, Nat.cast_id, smul_eq_mul] at he
  norm_num at he
  omega

/-- Exact partition of the edge count, keeping the K₄ correction
on the right of the remaining six-vertex count. -/
theorem six_count :
    (G.edgeFinset.filter fun e => commonCount G e = 0).card +
      5*S G + 3*T G + 6*K G = G.edgeFinset.card := by
  have he := sum_zero hd (fun n => if n ≠ 0 then (1:ℕ) else 0) (by decide)
  simp only [Finset.sum_boole, Nat.cast_id, smul_eq_mul] at he
  norm_num at he
  have hc := Finset.card_filter_add_card_filter_not
    (s := G.edgeFinset) (fun e => commonCount G e = 0)
  omega

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
