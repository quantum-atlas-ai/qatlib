/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Cycle
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.MaxCut
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.CommonCount
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The common edge value away from the odd boundary

For 2p+2 ≤ N the two nonbacktracking branches are disjoint paths.
Use the exact regular-tree iteration with branching factor one
and undo its angle scaling. The result is a local function of the
angles and p, independent of the size or labeling of the ring.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {p : ℕ}

/-- The single edge function in Section IV evaluated by two chains
of length p. The iteration scales the original cost angles by one half. -/
def pathValue (β γ : Fin p → ℝ) : ℝ :=
  (1 - (rootSum β (fun i => γ i/2) 1 p).re) / 2

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] {u v : V}

omit [Fintype V] [Fintype G.edgeSet] in
/-- A common neighbor would occur in both halves of the depth-one cone. -/
theorem no_common (hg : LargeGirth G 1) (a : G.Adj u v) : Cubic.commonCount G s(u,v) = 0 := by
  rw [Cubic.commonCount_mk,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [Finset.mem_inter,mem_neighborFinset,mem_neighborFinset] at hx
  refine Finset.disjoint_left.mp (halves hg a) (show x ∈ branch G 1 v u from ?_) ?_
  · exact mem_branch_succ.mpr (Or.inr ⟨x,mem_children.mpr ⟨hx.2.ne.symm,hx.1⟩,
      root_mem _ _ _ _⟩)
  · exact mem_branch_succ.mpr (Or.inr ⟨x,mem_children.mpr ⟨hx.1.ne.symm,hx.2⟩,
      root_mem _ _ _ _⟩)

variable (hd : G.IsRegularOfDegree 2) (hc : G.Connected) (hn : 2*p+2 ≤ Fintype.card V)
include hd hc hn

omit [DecidableEq V] in
/-- The exact girth requirement for avoiding collisions in the two paths. -/
theorem no_collision : LargeGirth G p :=
  largeGirth_of_girth (by rw [girth_eq hd hc]; omega)

/-- Each side has a single continuation and the two sides together
account for exactly 2p+2 distinct qubits. -/
theorem path_size (a : G.Adj u v) :
    (sitesAt G p u v).card = 2*p+2 ∧
    Disjoint (branch G p v u) (branch G p u v) ∧
    (∀ x y, G.Adj x y → (children G x y).card = 1) := by
  have hg := no_collision hd hc hn
  refine ⟨?_,halves hg a,fun _ _ h => children_card (D := 1) hd h⟩
  rw [sitesAt_card (D := 1) hg hd a]
  simp
  omega

/-- The full quantum expectation for a physical edge equals the
same root function for every ring satisfying the size condition. -/
theorem common_edge (β γ : Fin p → ℝ) (a : G.Adj u v) :
    Graph.edgeScore G β γ s(u,v) = pathValue β γ := by
  have h := edge_formula (D := 1) β (fun i => γ i/2) (no_collision hd hc hn) hd a
  rw [edgeMean_coe,prepare_scaled] at h
  have he : (fun i => 2 / Real.sqrt (1:ℕ) * (γ i / 2)) = γ := by
    funext i
    simp
    ring
  rw [he,expectation_born] at h
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re] at hr
  rw [Graph.edgeScore,pathValue,hr]

/-- The single type has weight N. The identity holds at all angles,
before any maximization or sampling. -/
theorem mean_path (β γ : Fin p → ℝ) :
    (Graph.instanceOf G).mean β γ = Fintype.card V * pathValue β γ := by
  rw [Graph.mean_sum]
  have he (e : Sym2 V) (h : e ∈ G.edgeFinset) : Graph.edgeScore G β γ e = pathValue β γ := by
    induction e using Sym2.inductionOn with
    | _ x y => exact common_edge hd hc hn β γ (mem_edgeFinset.mp h)
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,edge_number hd]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
