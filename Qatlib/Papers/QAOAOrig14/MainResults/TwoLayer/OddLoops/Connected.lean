/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Family
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Connectedness of the two-track family

Travel within each track by consecutive forward steps, with a
single matching edge taking the initial port to the opposite track.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open SimpleGraph

variable {m : ℕ}

/-- The canonical successor rule, without wraparound. -/
theorem forward_succ (i : Fin m) : i.castSucc + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i),Fin.val_castSucc,Fin.val_succ]

private theorem within (j : Fin (m+1)) (s : Bool) (i : Fin 15) :
    (graph m).Reachable (j,s,0) (j,s,i) := by
  induction i using Fin.induction with
  | zero => exact .rfl
  | succ i ih =>
    apply ih.trans
    apply Adj.reachable
    refine ⟨0,?_⟩
    have h : i.castSucc ≠ 14 := (Fin.castSucc_lt_last i).ne
    change next (m := m) (j,s,i.castSucc) = _
    simp [next,move,h]

private theorem along (s : Bool) (j : Fin (m+1)) :
    (graph m).Reachable (0,s,0) (j,s,0) := by
  induction j using Fin.induction with
  | zero => exact .rfl
  | succ j ih =>
    apply (ih.trans (within j.castSucc s 14)).trans
    apply Adj.reachable
    refine ⟨0,?_⟩
    change next (m := m) (j.castSucc,s,14) = _
    rw [← forward_succ]
    rfl

/-- The graph is connected for every positive number of cells. -/
theorem connected (m : ℕ) : (graph m).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨(0,false,0),?_⟩
  rintro ⟨j,s,i⟩
  have hp : (graph m).Reachable (0,false,0) (0,s,0) := by
    cases s
    · exact .rfl
    · exact Adj.reachable (show (graph m).Adj _ _ from ⟨2,rfl⟩)
  exact (hp.trans (along s j)).trans (within j s i)

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
