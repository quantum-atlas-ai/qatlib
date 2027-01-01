/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexControl
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Low-rate comparison with the unmarked cliques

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

/-- The flat vector with the entire marked row omitted. The oracle
annihilates it at every rate. -/
def outside (u : Vertex m) := flat m - (ρ m:ℂ) • club u.1

/-- Zero amplitude at the mark. -/
theorem outside_at (u : Vertex m) : outside u u = 0 := by
  rw [outside,PiLp.sub_apply,PiLp.smul_apply,flat_at,club_at,ite_eq_left rfl,smul_eq_mul,sq,sub_self]

/-- Omitting a single clique costs at most 2/√M in state norm. -/
theorem outside_close (hm : 0 < m) (u : Vertex m) :
    ‖start m - outside u‖ ≤ 2*ρ m := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flat m) _).trans ?_
  rw [outside,sub_sub_cancel,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos hm),club_norm hm,mul_one]
  nlinarith [flat_error hm,rho_pos hm,rho_le hm]

/-- Expansion of a physical pulse without any sign restriction. -/
theorem free_rate (u : Vertex m) (γ : ℝ) (w : Vec m) :
    op (search u γ) w = (-(γ:ℂ)) • op (adjacency m) w - w u • ket u := by
  rw [← mark_value]
  simp only [search,map_sub,map_smul]
  rfl

/-- The defect is supported on just the omitted row and its reverse. -/
theorem outside_residual (u : Vertex m) (γ : ℝ) :
    op (search u γ) (outside u) - (energy m γ:ℂ) • outside u =
      ((γ:ℂ)*ρ m) • (column u.1 - club u.1) := by
  rw [free_rate,outside_at,zero_smul,outside,map_sub,map_smul,flat_action,club_action]
  unfold energy
  push_cast
  module

/-- Exact rate dependence of the resulting norm upper bound. -/
theorem outside_error (hm : 0 < m) (u : Vertex m) (γ : ℝ) :
    ‖op (search u γ) (outside u) - (energy m γ:ℂ) • outside u‖ ≤ |γ| * ρ m*2 := by
  rw [outside_residual,norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rho_pos hm)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (rho_pos hm).le)
  exact (norm_sub_le _ _).trans_eq (by rw [club_norm hm,column_norm hm]; norm_num)

/-- At all rates up to B/M the same reference has O(M^(-3/2)) residual. -/
theorem limited (hm : 0 < m) (u : Vertex m) (h : |γ| ≤ b/(m:ℝ)) :
    ‖op (search u γ) (outside u) - (energy m γ:ℂ) • outside u‖ ≤ 2*b*(ρ m)^3 := by
  refine (outside_error hm u γ).trans ?_
  have hb : b/(m:ℝ) = b*(ρ m)^2 := by rw [rho_sq,mul_one_div]
  rw [hb] at h
  linarith [mul_le_mul_of_nonneg_right h (rho_pos hm).le]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
