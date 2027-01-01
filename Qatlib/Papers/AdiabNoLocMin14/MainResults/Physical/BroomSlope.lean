/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomRows
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomBasin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The reflected slopes have one sign all along the handle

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

variable {ψ : Sites k → ℝ}

/-- Summing the second difference backward from the reflecting wall gives a positive
multiple of E−r on every handle edge. -/
theorem tail_slope (hk : 1 ≤ k) (he : IsEigenstate (graph k) (field r) ψ E)
    (hp : ∀ i, 0 < ψ i) (j : ℕ) (hj : 0 < j) (hl : j < k+1) :
    ∃ b : ℝ, 0 < b ∧ slope (trace ψ) j = (E-r)*b := by
  let i : Fin (k+1) := ⟨j,hl⟩
  have hi : i ≠ 0 := fun h => hj.ne' (congrArg Fin.val h)
  have hd := on_rod he i hi
  rw [deltaSq_pathGraph (by omega),← slope_succ_sub] at hd
  change slope (trace ψ) (j+1)-slope (trace ψ) j = (r-E)*ψ (rod i) at hd
  by_cases hh : j+1 < k+1
  · obtain ⟨b,hb,hb'⟩ := tail_slope hk he hp (j+1) (by omega) hh
    exact ⟨b+ψ (rod i),add_pos hb (hp _),by linarith⟩
  · rw [show j+1 = k+1 by omega,slope_last (by omega)] at hd
    exact ⟨ψ (rod i),hp _,by linarith⟩
termination_by k+1-j

/-- The slope identity written using two adjacent vertices. -/
theorem link (hk : 1 ≤ k) (he : IsEigenstate (graph k) (field r) ψ E)
    (hp : ∀ i, 0 < ψ i) {i j : Fin (k+1)} (h : i.val+1 = j.val) :
    ∃ b : ℝ, 0 < b ∧ ψ (rod j)-ψ (rod i) = (E-r)*b := by
  obtain ⟨b,hb,hb'⟩ := tail_slope hk he hp j.val (by omega) j.isLt
  rw [slope_eq_sub (by omega) j.isLt] at hb'
  have ht : (⟨j.val-1,by omega⟩ : Fin (k+1)) = i := Fin.ext (by dsimp only; omega)
  rw [ht] at hb'
  exact ⟨b,hb,hb'⟩

/-- For a positive rescaling no leaf can be a weak maximum. -/
theorem no_leaf (he : IsEigenstate (graph k) (field r) ψ E)
    (hp : ∀ i, 0 < ψ i) (hr : 0 < r) (j : Fin k) :
    ¬IsLocalMax (graph k) ψ (leaf j) :=
  fun hj => (leaf_small he hp hr j).not_ge (hj (rod 0) rfl)

/-- Between adjacent sites of a flat handle the two amplitudes agree. -/
theorem handle_equal (hk : 1 ≤ k) (he : IsEigenstate (graph k) (field r) ψ r)
    (hp : ∀ i, 0 < ψ i) {i j : Fin (k+1)} (ha : (pathGraph (k+1)).Adj i j) :
    ψ (rod i) = ψ (rod j) := by
  rw [pathGraph_adj] at ha
  rcases ha with h|h
  · obtain ⟨_,_,ht⟩ := link hk he hp h
    linarith
  · obtain ⟨_,_,ht⟩ := link hk he hp h
    linarith

/-- All handle sites are weak maxima if the ground energy equals the rod potential. -/
theorem flat_peak (hk : 1 ≤ k) (he : IsEigenstate (graph k) (field r) ψ r)
    (hp : ∀ i, 0 < ψ i) (hr : 0 < r) (i : Fin (k+1)) :
    IsLocalMax (graph k) ψ (rod i) := by
  rintro (j|j) ha
  · exact (handle_equal hk he hp ha).symm.le
  · change i = 0 at ha
    subst i
    exact (leaf_small he hp hr j).le

/-- Below the rod energy, a peak can only occur at the center. -/
theorem falls (hk : 1 ≤ k) (he : IsEigenstate (graph k) (field r) ψ E)
    (hp : ∀ i, 0 < ψ i) (hr : 0 < r) (he' : E < r)
    (x : Sites k) (hx : IsLocalMax (graph k) ψ x) : x = rod 0 := by
  rcases x with i|j
  · by_cases hi : i = 0
    · exact congrArg rod hi
    have h : 0 < i.val := Nat.pos_of_ne_zero fun hh => hi (Fin.ext hh)
    let j : Fin (k+1) := ⟨i.val-1,by omega⟩
    have hs : j.val+1 = i.val := Nat.sub_add_cancel h
    obtain ⟨b,hb,eh⟩ := link hk he hp hs
    have ha : (graph k).Adj (rod i) (rod j) := (pathGraph_adj_of_val_succ hs).symm
    have hl := hx _ ha
    exact ((sub_nonneg.mpr hl).not_gt (eh.trans_lt
      (mul_neg_of_neg_of_pos (sub_neg.mpr he') hb))).elim
  · exact (no_leaf he hp hr j hx).elim

/-- Above the rod energy, a peak can only occur at the far tip. -/
theorem rises (hk : 1 ≤ k) (he : IsEigenstate (graph k) (field r) ψ E)
    (hp : ∀ i, 0 < ψ i) (hr : 0 < r) (he' : r < E)
    (x : Sites k) (hx : IsLocalMax (graph k) ψ x) : x = rod (Fin.last k) := by
  rcases x with i|j
  · by_cases hi : i = Fin.last k
    · exact congrArg rod hi
    have hl : i.val < k := by
      by_contra h
      exact hi (Fin.ext (by rw [Fin.val_last]; omega))
    let j : Fin (k+1) := ⟨i.val+1,by omega⟩
    have hs : i.val+1 = j.val := rfl
    obtain ⟨b,hb,eh⟩ := link hk he hp hs
    have ha : (graph k).Adj (rod i) (rod j) := pathGraph_adj_of_val_succ hs
    exact ((sub_nonpos.mpr (hx _ ha)).not_gt
      ((mul_pos (sub_pos.mpr he') hb).trans_eq eh.symm)).elim
  · exact (no_leaf he hp hr j hx).elim

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
