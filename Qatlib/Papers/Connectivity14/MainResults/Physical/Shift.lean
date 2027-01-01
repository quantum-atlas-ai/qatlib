/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A scalar energy shift on the full vertex register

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

/-- Shift the Hamiltonian by a scalar energy. -/
def shifted (H : Matrix ι ι ℂ) (E : ℝ) := H - (E:ℂ) • (1 : Matrix ι ι ℂ)

omit [Fintype ι] in
/-- A real energy shift preserves Hermiticity. -/
theorem shifted_hermitian (hh : H.IsHermitian) (E : ℝ) : (shifted H E).IsHermitian :=
  hh.sub (Matrix.isHermitian_one.smul (show IsSelfAdjoint (E:ℂ) by
    simp [IsSelfAdjoint, RCLike.star_def]))

/-- The residual is the action of the shifted matrix. -/
theorem shifted_eval (H : Matrix ι ι ℂ) (E : ℝ) (v : EuclideanSpace ℂ ι) :
    op (shifted H E) v = op H v - (E:ℂ) • v := by
  rw [shifted,map_sub,map_smul,map_one]
  rfl

/-- Evolution changes by a common phase. -/
theorem shift_phase (H : Matrix ι ι ℂ) (E t : ℝ) (v : EuclideanSpace ℂ ι) :
    walk H t v = phase E t • walk (shifted H E) t v := by
  let S := (E:ℂ) • (1 : Matrix ι ι ℂ)
  have hs : Commute (shifted H E) S :=
    (Commute.one_right (shifted H E)).smul_right _
  have he : HamiltonianEvolution H t =
      HamiltonianEvolution (shifted H E) t * HamiltonianEvolution S t := by
    unfold HamiltonianEvolution
    rw [← Matrix.exp_add_of_commute _ _ ((hs.smul_left _).smul_right _),
      ← smul_add,shifted,show S = _ from rfl,sub_add_cancel]
  have hw : walk S t v = phase E t • v := by
    apply eigen
    unfold S
    rw [map_smul,map_one]
    rfl
  rw [walk,he,map_mul]
  change walk (shifted H E) t (walk S t v) = _
  rw [hw,map_smul]

end Qatlib.Papers.Connectivity14.MainResults.Physical
