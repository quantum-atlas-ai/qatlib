/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Equation
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Approximation
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Defect
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The entire trajectory in the native vertex space

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E : ℝ}

/-- The shift removes the uniform energy from the adjacency model. -/
theorem generator_hermitian (h : G.IsSRGWith n k l m) (w : V) (γ : ℝ) :
    (generator G w γ).IsHermitian := by
  rw [← shift h]
  exact shifted_hermitian (hamiltonian_hermitian G w γ) _

/-- Error in the equation from the uniform state to the partner. -/
theorem initial_error (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) :
    ‖op (generator G w γ) (initial V) + (ρ n:ℂ) • partner G w n k m‖ ≤
      ρ n * (2*ρ k) := by
  have hp : 0 < ρ n := rho_pos (by omega)
  rw [initial_action h,neg_add_eq_sub,← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (partner_close h hk hb hm w) hp.le

/-- Error in the converse equation, expressed using the relative rate. -/
theorem return_error (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) :
    ‖op (generator G w γ) (partner G w n k m) + (ρ n:ℂ) • initial V‖ ≤
      |deviation n k m γ| * 2 := by
  have hn : 0 < n := by omega
  rw [partner_action h hk hb hm,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [ket_norm,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos hn),initial_norm h hn,mul_one]
  linarith only [rho_le hn]

/-- Residual accumulated at the scale of the square root of the order. -/
def loss (n k m : ℕ) (γ : ℝ) := 2*ρ k + 2*Real.sqrt n * |deviation n k m γ|

/-- Finite-size trajectory estimate relative to the exact pair of
trial vectors, valid for every nonnegative observation time. -/
theorem trajectory (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) (ht : 0 ≤ t) :
    ‖walk (generator G w γ) t (initial V) -
      (stay (ρ n) t • initial V + move (ρ n) t • partner G w n k m)‖ ≤
        (t*ρ n)*loss n k m γ := by
  have hn : 0 < n := by omega
  refine (oscillation (generator_hermitian h w γ) ht
    (initial_error h hk hb hm w γ) (return_error h hk hb hm w γ)).trans_eq ?_
  have hid : ρ n * Real.sqrt n = 1 := inv_mul_cancel₀ (by positivity)
  unfold loss
  linear_combination (-2*t*|deviation n k m γ|) * hid

/-- Error of the marked amplitude, with the true initial overlap
included rather than treating the starting direction as orthogonal. -/
theorem amplitude (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) (ht : 0 ≤ t) :
    ‖walk (generator G w γ) t (initial V) w - move (ρ n) t‖ ≤
      t*ρ n*loss n k m γ + ρ n := by
  have he := (vertex_error _ _ w).trans (trajectory h hk hb hm w γ ht)
  rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,partner_at,initial_at h,
    smul_eq_mul,smul_eq_mul,mul_one] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he ?_)
  rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos (by omega : 0 < n))]
  exact mul_le_of_le_one_left (rho_pos (by omega)).le (stay_bound _ _)

/-- A time-uniform comparison on bounded multiples of √n follows by
substituting the desired time. The right hand side is fully explicit. -/
theorem sine (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) (ht : 0 ≤ t) :
    |success G w γ t - Real.sin (t/Real.sqrt n)^2| ≤
      2*(t*ρ n*loss n k m γ + ρ n) := by
  let a := walk (generator G w γ) t (initial V) w
  let b := move (ρ n) t
  have ha : ‖a‖ ≤ 1 := (PiLp.norm_apply_le _ w).trans_eq
    ((walk_norm (generator_hermitian h w γ) t _).trans (initial_norm h (by omega)))
  have hb' : ‖b‖ ≤ 1 := by
    have he : ‖b‖^2 ≤ 1 := (move_weight n t).trans_le (Real.sin_sq_le_one _)
    nlinarith
  rw [laplacian h,← move_weight,sq_sub_sq,abs_mul,abs_of_nonneg
    (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have he := (abs_norm_sub_norm_le a b).trans (amplitude h hk hb hm w γ ht)
  exact mul_le_mul (by change ‖a‖+‖b‖ ≤ 2;linarith) he (abs_nonneg _) (by norm_num)

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
