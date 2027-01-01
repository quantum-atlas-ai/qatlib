/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Scaling
public import Qatlib.Foundations.Discrete.Graphs.GraphModelMath.SrgQuotient.Hamiltonian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The measured three cells and the symmetric matrix in (4)

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix ScalarModels

namespace Cells

variable {N k l m b x y z r γ : ℝ}

/-- The second positive coupling in the normalized cell basis. -/
def link (k l m : ℝ) := Real.sqrt (m*(k-l-1))

/-- The matrix in (4), with the oracle and hopping rate included. -/
def normal (k l m γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1,-γ*Real.sqrt k,0; -γ*Real.sqrt k,-γ*l,-γ*link k l m;
     0,-γ*link k l m,-γ*(k-m)]

/-- Balance along the edge between the two nontrivial cells. -/
theorem link_right (hk : 0 < k) (hb : 0 < b) (hm : 0 < m)
    (he : k*(k-l-1) = b*m) : link k l m * Real.sqrt k = m*Real.sqrt b := by
  have ht : 0 < k-l-1 := pos_of_mul_pos_right (he.symm ▸ mul_pos hb hm) hk.le
  unfold link
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hk.le,Real.sq_sqrt hb.le]
  linarith only [congrArg (fun t => m*t) he]

/-- The opposite direction gives the same symmetric coupling. -/
theorem link_left (hk : 0 < k) (hb : 0 < b) (hm : 0 < m)
    (he : k*(k-l-1) = b*m) : link k l m * Real.sqrt b = Real.sqrt k*(k-l-1) := by
  apply mul_right_cancel₀ (Real.sqrt_pos.mpr hk).ne'
  rw [mul_right_comm,link_right hk hb hm he, mul_right_comm (Real.sqrt k),
    ← pow_two,Real.sq_sqrt hk.le,he, mul_assoc,← pow_two,Real.sq_sqrt hb.le,mul_comm]

/-- Complexification of the real three-state matrix. -/
def cx (A : Matrix (Fin 3) (Fin 3) ℝ) := A.map Complex.ofReal

/-- Identification with the existing diagonal normalization of the
physical quotient, including the rate zero as an algebraic boundary. -/
theorem normal_eq {K B L M : ℕ} (hk : 0 < K) (hb : 0 < B) (hm : 0 < M)
    (he : (K:ℝ)*(K-L-1) = (B:ℝ)*M) (γ : ℝ) :
    normalHamiltonian K B L M γ = cx (normal K L M γ) := by
  have h1 := link_right (by positivity) (by positivity) (by positivity) he
  have h2 := link_left (by positivity) (by positivity) (by positivity) he
  have e1 := congrArg Complex.ofReal h1
  have e2 := congrArg Complex.ofReal h2
  have e0 := congrArg Complex.ofReal (Real.sq_sqrt (Nat.cast_nonneg K))
  push_cast at e1 e2 e0
  have hK : (Real.sqrt K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hB : (Real.sqrt B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i j
  rw [normalHamiltonian,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [reduced,cellScales,quotient,markProjector,cx,normal]
  all_goals field_simp
  all_goals first
    | linear_combination -(γ:ℂ) * e0
    | linear_combination -(γ:ℂ) * e1
    | linear_combination -(γ:ℂ) * e2

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
