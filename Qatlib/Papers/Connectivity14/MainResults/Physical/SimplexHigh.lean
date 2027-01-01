/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A short-time obstruction uniform in arbitrarily large jumping rates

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

/-- Even for an unbounded first jumping rate the scalar in the
off-resonant correction remains bounded in absolute value. -/
theorem adjust (hm : 0 < m) (h : 2/(m:ℝ) < |γ|) :
    ∃ q : ℝ, (γ*m-1)*q = 1 ∧ |q| ≤ 1 ∧ |γ*q| ≤ 2*(ρ m)^2 := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast hm
  have hr : 2 < |γ*m| := by rw [abs_mul,abs_of_pos hn]; exact (div_lt_iff₀ hn).mp h
  have hh : 1 ≤ |γ*m-1| := by
    have hh := abs_add_le (γ*m-1) 1
    rw [sub_add_cancel,abs_one] at hh
    linarith
  have hne : γ*m-1 ≠ 0 := abs_pos.mp (by linarith)
  let q := (γ*m-1)⁻¹
  have he : (γ*m-1)*q = 1 := mul_inv_cancel₀ hne
  have hq : |q| ≤ 1 := by unfold q;rw [abs_inv]; exact inv_le_one_of_one_le₀ hh
  refine ⟨q,he,hq,?_⟩
  have ha : γ*q = (1+q)*(ρ m)^2 := by
    apply mul_left_cancel₀ hn.ne'
    rw [mul_left_comm _ (1+q),rho_square hm,mul_one]
    linarith
  rw [ha,abs_mul,abs_of_nonneg (sq_nonneg (ρ m))]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by rw [abs_one];linarith))
    (sq_nonneg _)

/-- A small correction at the mark itself. Its coefficient varies with
the jumping rate. -/
def adjusted (u : Vertex m) (q : ℝ) := flat m + ((q:ℂ)*(ρ m:ℂ)^2) • ket u

/-- The correction is uniformly inexpensive. -/
theorem adjusted_close (hm : 0 < m) (u : Vertex m) {q : ℝ} (hq : |q| ≤ 1) :
    ‖start m - adjusted u q‖ ≤ 2*ρ m := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flat m) _).trans ?_
  rw [adjusted,norm_sub_rev (flat m),add_sub_cancel_left,norm_smul,norm_mul,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (rho_pos hm),ket_norm,mul_one]
  nlinarith [flat_error hm,rho_pos hm,rho_le hm,mul_le_mul_of_nonneg_right hq (sq_nonneg (ρ m))]

/-- Cancellation of the large term at the marked site. -/
theorem adjusted_residual (hm : 0 < m) (u : Vertex m) {q : ℝ} (hq : (γ*m-1)*q = 1) :
    op (search u γ) (adjusted u q) - (energy m γ:ℂ) • adjusted u q =
      ((γ*q:ℝ):ℂ) • (-(ρ m:ℂ) • club u.1 + (ρ m:ℂ)^2 • (ket u - ket (flip u))) := by
  have he : (((γ:ℂ)*m-1)*q-1) = 0 := sub_eq_zero.mpr (by exact_mod_cast hq)
  have h₁ : (((γ:ℂ)*m-1)*q-1) • ((ρ m:ℂ)^2 • ket u) = 0 := by
    rw [he,zero_smul]
  have h₂ : ((m:ℂ)*(ρ m:ℂ)^2-1) • (((γ:ℂ)*q*ρ m) • club u.1) = 0 := by
    rw [rho_complex hm,sub_self,zero_smul]
  rw [← add_zero (((γ*q:ℝ):ℂ) • _),← h₁]
  conv_rhs => rw [← sub_zero (_ + _),← h₂]
  rw [free_rate,adjusted,map_add,map_smul,flat_action,ket_action hm,
    PiLp.add_apply,PiLp.smul_apply,flat_at,ket_at,ite_eq_left rfl,smul_eq_mul]
  unfold energy
  push_cast
  module

/-- A rate-independent state derivative bound in the fast-hopping regime. -/
theorem adjusted_error (hm : 0 < m) (u : Vertex m) {q : ℝ}
    (hq : (γ*m-1)*q = 1) (hb : |γ*q| ≤ 2*(ρ m)^2) :
    ‖op (search u γ) (adjusted u q) - (energy m γ:ℂ) • adjusted u q‖ ≤ 6*(ρ m)^3 := by
  have hp := rho_pos hm
  rw [adjusted_residual hm u hq,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  simp only [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    club_norm hm,mul_one,norm_pow]
  have he := norm_sub_le (ket u) (ket (flip u))
  rw [ket_norm,ket_norm] at he
  have ht := mul_le_mul_of_nonneg_right (rho_le hm) (pow_nonneg hp.le 3)
  linarith [mul_le_mul_of_nonneg_left he (pow_nonneg hp.le 4)]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
