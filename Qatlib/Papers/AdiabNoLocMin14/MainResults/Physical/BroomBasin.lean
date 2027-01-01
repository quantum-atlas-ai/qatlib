/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-basin levels and the role of the terminal basis state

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

/-- The entire handle is connected inside every induced set containing it. -/
theorem with_rod (S : Set (Sites k)) (h : ∀ i, rod i ∈ S) :
    ((graph k).induce S).Preconnected := by
  let φ : pathGraph (k+1) →g (graph k).induce S := {
    toFun := fun i => ⟨rod i,h i⟩
    map_rel' := by intro i j ha; exact ha }
  have hr (v : S) : ((graph k).induce S).Reachable (φ 0) v := by
    rcases v with ⟨i|j,hv⟩
    · exact ((chain_connected (Nat.succ_pos k)).preconnected 0 i).map φ
    · have hh : ((graph k).induce S).Adj (φ 0) ⟨leaf j,hv⟩ := by
        change (0 : Fin (k+1)) = 0
        rfl
      exact hh.reachable
  exact fun x y => (hr x).symm.trans (hr y)

/-- The broom cost is single basin, including the flat part of the handle. -/
theorem basin (k : ℕ) : IsSingleBasin (graph k) cost := by
  intro e
  by_cases h : 1 < e
  · refine with_rod _ fun i => ?_
    change cost (rod i) < e
    rw [cost]
    split <;> linarith
  have ht (u : Sites k) (hu : cost u < e) : u = rod 0 := by
    rcases u with i|j
    · rw [cost] at hu
      split at hu
      · rename_i hi
        exact congrArg rod hi
      · linarith
    · rw [cost] at hu
      linarith
  intro x y
  have he : x = y := Subtype.ext ((ht _ x.property).trans (ht _ y.property).symm)
  subst y
  exact ⟨.nil⟩

/-- The cost range stays equal to two as the number of leaves grows. -/
theorem range (hk : 1 ≤ k) : width (cost : Sites k → ℝ) = 2 := by
  let j : Fin k := ⟨0,hk⟩
  have he := inside_width (cost : Sites k → ℝ) (leaf j) (rod 0)
  rw [cost,cost,ite_eq_left rfl,sub_zero] at he
  refine le_antisymm ?_ he
  have hl : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (cost : Sites k → ℝ) := by
    apply (Finset.le_inf'_iff _ _).mpr
    rintro (i|i) _
    · rw [cost]; split <;> norm_num
    · rw [cost]; norm_num
  have hu : Finset.univ.sup' Finset.univ_nonempty (cost : Sites k → ℝ) ≤ 2 := by
    apply (Finset.sup'_le_iff _ _).mpr
    rintro (i|i) _
    · rw [cost]; split <;> norm_num
    · rw [cost]
  unfold width
  linarith

/-- A basis vector at the central vertex fails the weak-peak test at a distant site. -/
theorem ends_split (hk : 2 ≤ k) :
    ¬IsSinglePeaked (graph k) (Pi.single (rod 0) (1:ℝ)) := by
  intro h
  have hn : rod (Fin.last k) ≠ rod 0 := by simp [rod,Fin.ext_iff,show k ≠ 0 by omega]
  have he := universal_neighbors h _ hn
  change (pathGraph (k+1)).Adj 0 (Fin.last k) at he
  simp only [pathGraph_adj,Fin.val_zero,Fin.val_last] at he
  omega

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
