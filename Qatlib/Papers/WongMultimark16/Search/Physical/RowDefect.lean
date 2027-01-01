/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.DefectBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The active-row error and uniform bounds at the longer time

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Accumulation of the coefficient that multiplies the row state. -/
def outCost (m p k : ℕ) (β : ℝ) :=
  ((k:ℝ)+2) * |Real.sqrt m*(β-firstCenter k)| * 2 * Real.sqrt p + remainderCost m p k β

/-- Bound for both residuals before multiplying by ρ cubed. -/
def exchangeCost (m p k : ℕ) (β : ℝ) :=
  inCost m p k β + ρ p * outCost m p k β

/-- The large row vector multiplies exactly one copy of the dimensionless
rate mismatch. -/
theorem leading_row_bound (R : Finset (Label m)) (hb : Near k β) :
    ‖((β*(β-firstCenter k)*markedWeight β:ℝ):ℂ) • indicator (rows R)‖ ≤
      ((k:ℝ)+2) * |Real.sqrt m*(β-firstCenter k)| * 2 * Real.sqrt R.card := by
  rw [real_norm,abs_mul,abs_mul,ind_norm,rows_card,Nat.cast_mul,
    Real.sqrt_mul (by positivity),abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hb.bound (abs_nonneg _)) hb.weight
    (abs_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
  ring

/-- The reverse equation includes the leading detuning term. -/
theorem Layout.out_bound (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ‖outDefect R F k β‖ ≤ outCost m R.card k β :=
  (norm_add_le _ _).trans (add_le_add (leading_row_bound R hb) (h.remainder_bound hm hb))

/-- A single uniform estimate for the unscaled residuals. -/
theorem Layout.shared_cost (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : Near k β) :
    ρ m * ‖inDefect R F k β‖ ≤ exchangeCost m R.card k β ∧
    ρ R.card * ‖outDefect R F k β‖ ≤ exchangeCost m R.card k β := by
  have hi := h.in_bound hm hb
  have ho := mul_le_mul_of_nonneg_left (h.out_bound hm hb) (rho_pos hp).le
  exact ⟨hi.trans (le_add_of_nonneg_right
    ((mul_nonneg (rho_pos hp).le (norm_nonneg _)).trans ho)),
    ho.trans (le_add_of_nonneg_left ((mul_nonneg (rho_pos hm).le (norm_nonneg _)).trans hi))⟩

/-- Joint bound on the physical pair, on the scale M^(-3/2). -/
theorem Layout.first_bounds (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : Near k β) (he : (m:ℝ)*γ = β) :
    ‖shifted F γ (initialMode F β) + (firstCoupling m R.card k:ℂ) • rowMode R F β‖ ≤
      (ρ m)^3 * exchangeCost m R.card k β ∧
    ‖shifted F γ (rowMode R F β) + (firstCoupling m R.card k:ℂ) • initialMode F β‖ ≤
      (ρ m)^3 * exchangeCost m R.card k β := by
  obtain ⟨hi,ho⟩ := h.shared_cost hm hp hb
  have hc := pow_nonneg (rho_pos hm).le 3
  constructor
  · rw [h.first_equation hm hp hb.one_lt he,norm_smul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (rho_pos hm),pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hc
  · rw [h.return_equation hm hb.one_lt he,norm_smul,norm_mul,norm_pow,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (rho_pos hm),abs_of_pos (rho_pos hp),mul_comm (ρ R.card),mul_assoc]
    exact mul_le_mul_of_nonneg_left ho hc

end Qatlib.Papers.WongMultimark16.Search.Physical
