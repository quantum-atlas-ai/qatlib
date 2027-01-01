/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit ground direction and excitation test at the crossing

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

open Qatlib.Concepts.GraphLaplacian.LaplacianPsd

/-- The entire handle is flat and the extra leaves carry amplitude 1/k. -/
def base : Sites k → ℝ
  | .inl _ => 1
  | .inr _ => 1/k

/-- Strict positivity at every actual site. -/
theorem base_pos (hk : 1 ≤ k) (v : Sites k) : 0 < base v := by
  rcases v with i|j <;> rw [base] <;> positivity

/-- The crossing of the handle potential and the ground energy occurs at r = k−1. -/
theorem base_eq (hk : 1 ≤ k) : IsEigenstate (graph k) (field (k-1)) base (k-1) := by
  have hn : (k:ℝ) ≠ 0 := by positivity
  funext x
  rw [hamiltonian_mulVec,degree_eq_mathlib,Pi.smul_apply,smul_eq_mul]
  rcases x with i|j
  · rw [degree,row]
    have ht : trace (base : Sites k → ℝ) = 1 := rfl
    rw [ht]
    by_cases hi : i = 0
    · simp [field,cost,base,hi,hn]
    · simp [field,cost,base,hi]
  · rw [← card_neighborFinset_eq_degree,neighbors_leaf,Finset.sum_singleton,
      Finset.card_singleton,Nat.cast_one,base,base,field,cost]
    field_simp
    ring

/-- Coordinate function, set to zero also at the extra leaves. -/
def coordinate : Sites k → ℝ
  | .inl i => i.val
  | .inr _ => 0

/-- Linear growth cancels in the interior. The only two residuals are at the two endpoints. -/
theorem residue (hk : 1 ≤ k) :
    hamiltonian (graph k) (field (k-1)) *ᵥ coordinate - (k-1:ℝ) • coordinate =
      (Pi.single (rod (Fin.last k)) 1 - Pi.single (rod 0) 1 : Sites k → ℝ) := by
  funext x
  rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hamiltonian_mulVec,degree_eq_mathlib]
  rcases x with i|j
  · rw [degree,row]
    have h0 : Fin.last k ≠ 0 := by simp [Fin.ext_iff,show k ≠ 0 by omega]
    by_cases hi : i = 0
    · subst i
      rw [sum_neighborFinset_of_zero _ _ rfl (by omega)]
      simp [coordinate,trace,rod,h0.symm]
    have hp : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    by_cases he : i = Fin.last k
    · subst i
      rw [degree_of_last _ hp rfl,sum_neighborFinset_of_last _ _ hp rfl]
      simp [field,cost,trace,coordinate,rod,h0,Nat.cast_sub hk]
      ring
    have hh : i.val+1 < k+1 := by
      have h : i.val ≠ k := fun e => he (Fin.ext e)
      omega
    rw [degree_of_interior _ hp hh,sum_neighborFinset_of_interior _ _ hp hh]
    simp [field,cost,trace,coordinate,rod,hi,he,Nat.cast_sub hp]
    ring
  · rw [neighbors_leaf,Finset.sum_singleton]
    simp [coordinate,rod]

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
