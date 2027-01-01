/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Physical
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Upper
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Odd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact optimum in the noncolliding regime of Section IV

The marked ring of size 2p+2 gives both the upper bound and
a feasible angle sequence saturating it. Every connected
two-regular graph of size at least 2p+2 shares the same
per-edge objective. The odd boundary N=2p+1 is separate.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Optimization

variable {p : ℕ}

/-- A feasible maximizer of the common path function exists at
every positive depth, independently of the eventual ring size. -/
theorem path_attained (hp : 0 < p) :
    ∃ a ∈ box p, pathValue a.1 a.2 = (2*(p:ℝ)+1)/(2*p+2) := by
  obtain _|k := p
  · omega
  have hn : 2*k+1+3 = 2*(k+1)+2 := by omega
  obtain ⟨a,ha,he⟩ := Signal.marked_mean hn
  refine ⟨a,ha,?_⟩
  unfold Signal.marked at he
  rw [Signed.signed_mean hn.ge] at he
  rw [eq_div_iff (by positivity)]
  push_cast at he ⊢
  linarith only [he]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hp : 0 < p) (hn : 2*p+2 ≤ Fintype.card V)
include hd hc hp hn

/-- The exact Section IV maximum for every positive depth and
every connected two-regular graph with N ≥ 2p+2. -/
theorem maximum_exact :
    maximum (Graph.instanceOf G) p = Fintype.card V * (2*(p:ℝ)+1) / (2*p+2) := by
  obtain ⟨a,ha,he⟩ := path_attained hp
  exact maximum_of_path hd hc hp hn ha he

/-- On even rings the fraction in Section IV is the exact ratio
against the attainable classical optimum. -/
theorem maximum_even (he : Even (Fintype.card V)) :
    maximum (Graph.instanceOf G) p =
      best (Graph.instanceOf G) * ((2*(p:ℝ)+1)/(2*p+2)) := by
  rw [maximum_exact hd hc hp hn,best_eq hd hc,ite_eq_left he,mul_div_assoc]

/-- On odd rings in range, the same expression is the expectation
per edge and the classical optimum is one edge smaller. -/
theorem maximum_odd (ho : ¬Even (Fintype.card V)) :
    maximum (Graph.instanceOf G) p =
      (best (Graph.instanceOf G) + 1) * ((2*(p:ℝ)+1)/(2*p+2)) := by
  rw [maximum_exact hd hc hp hn,best_eq hd hc,ite_eq_right ho,sub_add_cancel,mul_div_assoc]

/-- Uniform comparison to every feasible classical cut on either parity. -/
theorem maximum_comparison (x : V → Bool) :
    Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.cut G.edgeFinset x *
      ((2*(p:ℝ)+1)/(2*p+2)) ≤ maximum (Graph.instanceOf G) p := by
  rw [maximum_exact hd hc hp hn,mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine ((optimum hd hc).2 (Set.mem_range_self x)).trans ?_
  split
  · exact le_rfl
  · exact sub_le_self _ zero_le_one

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
