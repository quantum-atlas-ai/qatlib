/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conservation tests for any constant simplex jumping rate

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

/-- The unmarked dynamics has the actual uniform state as an eigenstate. -/
theorem unmarked (m : ℕ) : op (adjacency m) (start m) = (m:ℂ) • start m := by
  ext1 v
  simp [at_state,row,start_at]

/-- At the uniform input the residual in energy units is exactly the
initial marked amplitude. It is bounded by 1/M independently of γ. -/
theorem initial_energy (hm : 0 < m) (u : Vertex m) (γ : ℝ) :
    ‖op (shifted (search u γ) (energy m γ)) (start m)‖ ≤ (ρ m)^2 := by
  have he : op (shifted (search u γ) (energy m γ)) (start m) =
      -(start m u • ket u) := by
    rw [shifted_eval,free_rate,unmarked]
    unfold energy
    push_cast
    module
  have hp := rho_pos (show 0 < m*(m+1) by positivity)
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  rw [he,norm_neg,norm_smul,ket_norm,mul_one,start_at,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,rho_sq,ρ,one_div]
  apply inv_anti₀ hn
  refine (Real.sqrt_sq hn.le).symm.le.trans (Real.sqrt_le_sqrt ?_)
  push_cast
  nlinarith

/-- The norm of the neighbor indicator equals √M. -/
theorem neighbor_norm (u : Vertex m) :
    ‖op (adjacency m) (ket u)‖ = Real.sqrt m := by
  have he : ∀ v, op (adjacency m) (ket u) v = adjacency m v u := by
    intro v
    rw [at_vertex,mulVec,dotProduct]
    simp [ket_at,mul_ite]
  have hv : ∀ v, ‖op (adjacency m) (ket u) v‖^2 =
      if adjacency m u v ≠ 0 then (1:ℝ) else 0 := by
    intro v
    rw [he]
    by_cases h : adjacency m u v ≠ 0
    · have hh := reverse_edge _ _ h
      rw [ite_eq_left h,entries,ite_eq_left (edge.mp hh),norm_one,one_pow]
    · have hn : adjacency m v u = 0 := of_not_not (fun g => h (reverse_edge _ _ g))
      simp [hn,h]
  have hs : ‖op (adjacency m) (ket u)‖^2 = (m:ℝ) := by
    rw [EuclideanSpace.norm_sq_eq,Finset.sum_congr rfl (fun v _ => hv v),← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast regular u
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hs)

/-- Test against the entire marked row, whose norm is one. -/
theorem test_club (hm : 0 < m) (u : Vertex m) (γ : ℝ) :
    ‖op (shifted (search u γ) (energy m γ)) (club u.1) -
      (-(ρ m:ℂ)) • ket u‖ ≤ |γ| * 2 := by
  have he : op (shifted (search u γ) (energy m γ)) (club u.1) -
      (-(ρ m:ℂ)) • ket u = (γ:ℂ) • (club u.1-column u.1) := by
    rw [shifted_eval,free_rate,club_action,club_at,ite_eq_left rfl]
    unfold energy
    push_cast
    module
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by rw [club_norm hm,column_norm hm];norm_num)

/-- A different test is effective far from resonance. -/
theorem test_ket (u : Vertex m) (γ : ℝ) :
    ‖op (shifted (search u γ) (energy m γ)) (ket u) -
      ((γ*m-1:ℝ):ℂ) • ket u‖ ≤ |γ| * Real.sqrt m := by
  have he : op (shifted (search u γ) (energy m γ)) (ket u) -
      ((γ*m-1:ℝ):ℂ) • ket u = (-(γ:ℂ)) • op (adjacency m) (ket u) := by
    rw [shifted_eval,free_rate,ket_at,ite_eq_left rfl,one_smul]
    unfold energy
    push_cast
    module
  rw [he,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,neighbor_norm]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
