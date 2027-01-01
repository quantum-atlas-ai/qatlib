/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Labeling
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The odd boundary in Section IV

The hypothesis 2p < N permits N = 2p+1. There the claimed
2p+2 distinct sites cannot fit, and the proposed value of M_p
would exceed the largest cut of the graph.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
include hd hc

/-- The exact classical optimum in the same clause model as Eq. (8). -/
theorem best_eq :
    best (Graph.instanceOf G) =
      if Even (Fintype.card V) then (Fintype.card V:ℝ) else (Fintype.card V:ℝ) - 1 := by
  have h := optimum hd hc
  obtain ⟨x,hx⟩ := h.1
  rw [best,Graph.instance_cost]
  refine le_antisymm (Finset.sup'_le _ _ fun y _ => h.2 (Set.mem_range_self y)) ?_
  exact hx ▸ Finset.le_sup' (cut G.edgeFinset) (Finset.mem_univ x)

/-- The failure at N=2p+1 holds at every positive depth, independently
of how the optimal angles are chosen. -/
theorem odd_boundary (p : ℕ) (hn : Fintype.card V = 2*p+1) :
    2*p < Fintype.card V ∧
    (∀ s : Finset V, s.card < 2*p+2) ∧
    maximum (Graph.instanceOf G) p <
      (Fintype.card V:ℝ) * (2*(p:ℝ)+1) / (2*p+2) := by
  have h := maximum_le_best (Graph.instanceOf G) p
  have ho : Odd (Fintype.card V) := ⟨p,hn⟩
  rw [best_eq hd hc,ite_eq_right (Nat.not_even_iff_odd.mpr ho),hn] at h
  refine ⟨by omega,fun s => lt_of_le_of_lt (Finset.card_le_univ s) (by omega),h.trans_lt ?_⟩
  rw [hn,lt_div_iff₀ (by positivity)]
  push_cast
  linarith

omit [Fintype V] [DecidableEq V] [G.LocallyFinite] [Fintype G.edgeSet] hd hc in
/-- A connected two-regular witness for every depth k+1. -/
theorem odd_family (k : ℕ) :
    let N := 2*k+3
    let p := k+1
    (cycleGraph N).Connected ∧ (cycleGraph N).IsRegularOfDegree 2 ∧ 2*p < N ∧
    (∀ s : Finset (Fin N), s.card < 2*p+2) ∧
    maximum (Graph.instanceOf (cycleGraph N)) p <
      (N:ℝ) * (2*(p:ℝ)+1) / (2*p+2) := by
  dsimp only
  obtain ⟨h,g⟩ := connected_regular (2*k)
  refine ⟨h,g,?_⟩
  simpa only [Fintype.card_fin] using
    odd_boundary g h (k+1) (by rw [Fintype.card_fin]; omega)

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
