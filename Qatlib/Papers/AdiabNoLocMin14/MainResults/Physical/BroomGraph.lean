/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TerminalPeak
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Descent
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A family testing the half-open peak condition in section six

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ} {r E s a : ℝ}

namespace Broom

open SimpleGraph

/-- The handle has k edges. Its first site is the common center of k extra leaves. -/
abbrev Sites (k : ℕ) := Fin (k+1) ⊕ Fin k

/-- Coordinates on the handle, including the center at zero. -/
abbrev rod (i : Fin (k+1)) : Sites k := Sum.inl i

/-- A degree-one neighbor of the common center. -/
abbrev leaf (j : Fin k) : Sites k := Sum.inr j

/-- Adjacency along the handle and to a leaf. -/
def adjacent : Sites k → Sites k → Prop
  | .inl i,.inl j => (pathGraph (k+1)).Adj i j
  | .inl i,.inr _ => i = 0
  | .inr _,.inl i => i = 0
  | .inr _,.inr _ => False

/-- The finite simple broom graph. -/
def graph (k : ℕ) : SimpleGraph (Sites k) where
  Adj := adjacent
  symm := ⟨by
    rintro (i|i) (j|j) h
    · exact (show (pathGraph (k+1)).Adj i j from h).symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i|j)
    · exact (pathGraph (k+1)).loopless.irrefl i
    · exact id⟩

instance (k : ℕ) : DecidableRel (graph k).Adj := by
  change DecidableRel (@adjacent k)
  rintro (i|i) (j|j) <;> rw [adjacent] <;> infer_instance

/-- Exactly 2k+1 sites. -/
theorem size (k : ℕ) : Fintype.card (Sites k) = 2*k+1 := by
  unfold Sites
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

/-- Costs zero at the center, one on the rest of the rod and two at the leaves. -/
def cost : Sites k → ℝ
  | .inl i => if i = 0 then 0 else 1
  | .inr _ => 2

/-- A common minimum with unit separation. -/
theorem minimum (k : ℕ) : AtLeast (cost : Sites k → ℝ) (rod 0) 1 := by
  rintro (i|j) h
  · have h' : i ≠ 0 := fun e => h (congrArg rod e)
    norm_num [cost,h']
  · norm_num [cost]

/-- Connectivity by descent in an auxiliary graph distance. -/
theorem connected (k : ℕ) : (graph k).Connected := by
  let d : Sites k → ℝ := Sum.elim (fun i => (i.val:ℝ)) (fun _ => 1)
  apply Descent.connected (W := d) (z := rod 0)
  rintro (i|j) h
  · have hi : 0 < i.val := by
      by_contra! he
      exact h (congrArg rod (Fin.ext (Nat.eq_zero_of_le_zero he)))
    let v : Fin (k+1) := ⟨i.val-1,by omega⟩
    have ha : (pathGraph (k+1)).Adj v i :=
      pathGraph_adj_of_val_succ (Nat.sub_add_cancel hi)
    refine ⟨rod v,ha.symm,?_⟩
    change (v.val:ℝ) < i.val
    exact_mod_cast (by dsimp [v]; omega : v.val < i.val)
  · exact ⟨rod 0,rfl,by simp [d,rod]⟩

/-- The neighbors on the handle are unchanged except for the added star at zero. -/
theorem neighbors_rod (i : Fin (k+1)) :
    (graph k).neighborFinset (rod i) =
      ((pathGraph (k+1)).neighborFinset i).disjSum
        (if i = 0 then (Finset.univ : Finset (Fin k)) else ∅) := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  rcases v with j|j
  · rw [Finset.inl_mem_disjSum,SimpleGraph.mem_neighborFinset]
    rfl
  · rw [Finset.inr_mem_disjSum]
    change i = 0 ↔ _
    by_cases h : i = 0 <;> simp [h]

/-- The common center is the sole neighbor of a leaf. -/
theorem neighbors_leaf (j : Fin k) : (graph k).neighborFinset (leaf j) = {rod 0} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
  rcases v with i|i <;> simp [graph,rod,leaf,adjacent]

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
