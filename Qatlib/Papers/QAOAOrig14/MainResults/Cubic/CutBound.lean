/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Equation
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The unsatisfied-edge bound in Section V

Each isolated triangle and each crossed square forces a loss of
at least one. Every complete four-site component loses at least
two. The count is certified for each measured bit string.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open scoped Classical

variable {V : Type} (x : V → Bool)

/-- One if a measured assignment misses an edge, zero otherwise. -/
def missed (e : Sym2 V) := 1 - (1 - parity x e) / 2

/-- Missed-edge weights are nonnegative on all unordered pairs. -/
theorem missed_nonneg (e : Sym2 V) : 0 ≤ missed x e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [missed,cut_indicator]
    split <;> norm_num

variable [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {s : Finset V} {a b c d : V}

/-- Every assignment misses at least one side of a triangle. -/
theorem missed_triangle (h : tri G a b c) :
    1 ≤ ∑ e ∈ internal G {a,b,c}, missed x e := by
  rw [three_sum h]
  simp only [missed,cut_indicator]
  cases x a <;> cases x b <;> cases x c <;> norm_num

/-- A second triangle costs at least one additional edge when
the two tips are joined. -/
theorem missed_pair (h : tri G a b c) (g : tri G a b d) (hn : c ≠ d) :
    (if G.Adj c d then 2 else 1 : ℝ) ≤ ∑ e ∈ internal G {a,b,c,d}, missed x e := by
  rw [four_sum h g hn]
  simp only [missed,cut_indicator]
  by_cases he : G.Adj c d <;> cases x a <;> cases x b <;> cases x c <;> cases x d <;>
    norm_num [he]

/-- The compulsory loss on a piece is one, one or two respectively. -/
theorem piece.missed (hs : piece G s) :
    byShape G s 1 1 2 ≤ ∑ e ∈ internal G s, Cubic.missed x e := by
  rcases hs with ⟨a,b,c,h,rfl,_⟩|⟨a,b,c,d,h,g,hn,rfl⟩
  · rw [byShape_triangle h]
    exact missed_triangle x h
  · rw [byShape_pair h g hn]
    exact missed_pair x h g hn

variable [Fintype V] [G.LocallyFinite] (hd : G.IsRegularOfDegree 3)
include hd

/-- The bound preceding Eq. (34), including the stronger correction
for every complete component in an arbitrary cubic graph. -/
theorem cut_bound :
    cut G.edgeFinset x ≤ 3*(Fintype.card V:ℝ)/2 - S G - T G - 2*K G := by
  have he : ∑ e ∈ G.edgeFinset, missed x e =
      3*(Fintype.card V:ℝ)/2 - cut G.edgeFinset x := by
    simp only [missed,cut,Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one,edge_number_real hd]
  have hb : T G • (1:ℝ) + S G • (1:ℝ) + K G • (2:ℝ) ≤ ∑ e ∈ G.edgeFinset, missed x e := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (covered_subset G)
      (fun e _ _ => missed_nonneg x e))
    rw [covered,Finset.sum_biUnion (internal_disjoint hd),← shape_sum]
    exact Finset.sum_le_sum fun _ hs => ((mem_pieces G).mp hs).missed x
  simp only [nsmul_eq_mul] at hb
  linarith only [he,hb]

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
