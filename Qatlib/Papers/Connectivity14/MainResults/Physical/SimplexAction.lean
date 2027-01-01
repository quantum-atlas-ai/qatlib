/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexStates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sparse identities for the physical simplex adjacency

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- A row sum of a uniform clique. -/
theorem row_club (i j : Label m) :
    row (club i).ofLp j = if j = i then (m:ℂ)*ρ m else 0 := by
  by_cases h : j = i <;> simp [row,club_at,h]

/-- A column meets each row except its own in exactly one point. -/
theorem row_column (i j : Label m) :
    row (column i).ofLp j = if j = i then 0 else (ρ m:ℂ) := by
  by_cases h : j = i
  · subst j
    exact (Finset.sum_eq_zero (fun k _ => by rw [column_at,ite_eq_right k.property])).trans
      (ite_eq_left rfl).symm
  let q : Arm j := ⟨i,Ne.symm h⟩
  have he : ∀ k : Arm j, k.val = i ↔ k = q := fun _ =>
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp [row,column_at,he,h]

/-- A basis state contributes to exactly one row. -/
theorem row_ket (u : Vertex m) (i : Label m) :
    row (ket u).ofLp i = if i = u.1 then 1 else 0 := by
  rcases u with ⟨j,l⟩
  by_cases h : i = j
  · subst i
    simp [row,ket_at]
  simp [row,ket_at,h]

/-- The flat state has exact adjacency eigenvalue M. -/
theorem flat_action (m : ℕ) : op (adjacency m) (flat m) = (m:ℂ) • flat m := by
  ext1 v
  simp [at_state,row,flat_at]

/-- A row maps to the row and its reversed column. -/
theorem club_action (i : Label m) :
    op (adjacency m) (club i) = ((m:ℂ)-1) • club i + column i := by
  ext1 v
  rw [at_state,row_club]
  simp only [PiLp.add_apply,PiLp.smul_apply,club_at,column_at,flip,smul_eq_mul]
  split <;> ring

/-- The leading term in the action on a column is proportional to the
flat state. -/
theorem column_action (hm : 0 < m) (i : Label m) :
    op (adjacency m) (column i) = ((m:ℂ)*ρ m) • flat m - column i := by
  ext1 v
  rw [at_state,row_column]
  have ht : ((m:ℂ)*ρ m) * (ρ m:ℂ)^2 = ρ m := by
    rw [mul_right_comm,rho_complex hm,one_mul]
  simp only [PiLp.sub_apply,PiLp.smul_apply,flat_at,column_at,flip,smul_eq_mul,ht]
  by_cases h : v.1 = i <;> simp [h]
  all_goals ring

/-- Action on the marked ket and on its reverse, uniformly. -/
theorem ket_action (hm : 0 < m) (u : Vertex m) :
    op (adjacency m) (ket u) = ((m:ℂ)*ρ m) • club u.1 - ket u + ket (flip u) := by
  ext1 v
  rw [at_state,row_ket,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,club_at]
  have he : ket u (flip v) = ket (flip u) v := by
    rw [ket_at,ket_at]
    exact if_congr (by rw [eq_comm,flip_iff]) rfl rfl
  have ht : ((m:ℂ)*ρ m) * ρ m = 1 := by rw [mul_assoc,← sq,rho_complex hm]
  by_cases h : v.1 = u.1 <;> simp [he,h,ht]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
