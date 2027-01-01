/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.OddEvaluation
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.Relabel
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Odd
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The correct optimum at the odd boundary of Section IV

At N = 2p+1 the physical ring of disagrees attains its classical
optimum N−1 with probability one. This replaces the extrapolated
formula exactly where the two paths first meet.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary

open Optimization Signal
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {p : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : Fintype.card V = 2*p+1)
include hd hc hn

/-- The full output vector of any odd ring of size 2p+1 has support
on optimal cuts at one feasible angle pair. -/
theorem optimal_support :
    ∃ a ∈ box p, ∀ x, state a.1 a.2 (cut G.edgeFinset) x ≠ 0 →
      cut G.edgeFinset x = best (Graph.instanceOf G) := by
  obtain ⟨n,f,_,_,hv⟩ := cycle_exists hd hc
  obtain ⟨a,ha,hs⟩ := ordinary_support (hv.symm.trans hn)
  refine ⟨a,ha,fun x hx => ?_⟩
  rw [cyclic_state f hd hc] at hx
  rw [cyclic_cut f hd hc,best_eq hd hc,ite_eq_right (Nat.not_even_iff_odd.mpr ⟨p,hn⟩),hv]
  refine (hs _ hx).trans ?_
  push_cast
  ring

/-- One measurement is optimal with probability one. The same angles
realize the classical optimum as the quantum mean. -/
theorem certain :
    ∃ a ∈ box p, objective (Graph.instanceOf G) a = best (Graph.instanceOf G) ∧
      (∑ x with cut G.edgeFinset x = best (Graph.instanceOf G),
        probability a.1 a.2 (cut G.edgeFinset) x) = 1 := by
  obtain ⟨a,ha,h⟩ := optimal_support hd hc hn
  refine ⟨a,ha,?_,?_⟩
  · rw [objective,Clauses.mean,Graph.instance_cost]
    calc
      _ = ∑ x, probability a.1 a.2 (cut G.edgeFinset) x * best (Graph.instanceOf G) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : state a.1 a.2 (cut G.edgeFinset) x = 0
        · simp [probability,hx]
        · rw [h x hx]
      _ = _ := by rw [← Finset.sum_mul,probability_total,one_mul]
  · refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
      (probability_total _ _ _)
    intro x _ hx
    have hz : state a.1 a.2 (cut G.edgeFinset) x = 0 := by
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h x hne⟩)
    simp [probability,hz]

/-- At and after the boundary depth, the maximum equals the true
classical optimum of the given odd ring. -/
theorem maximum_later {q : ℕ} (hq : p ≤ q) :
    maximum (Graph.instanceOf G) q = best (Graph.instanceOf G) := by
  obtain ⟨a,ha,he,_⟩ := certain hd hc hn
  refine le_antisymm (maximum_le_best _ _) ?_
  have hl := le_maximum (Graph.instanceOf G) ha
  rw [he] at hl
  exact hl.trans (depth_monotone _ hq)

/-- The replacement for the invalid boundary value is exactly N−1. -/
theorem maximum_boundary :
    maximum (Graph.instanceOf G) p = (Fintype.card V:ℝ) - 1 := by
  rw [maximum_later hd hc hn le_rfl,best_eq hd hc,ite_eq_right (Nat.not_even_iff_odd.mpr ⟨p,hn⟩)]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary
