/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
public import Qatlib.Papers.WongMultimark16.Search.Physical.LastWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Retaining the long-time diagonal mismatch of the row mode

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

/-- Diagonal detuning measured against the physical first gap. -/
def firstRatio (m p k : ℕ) (β : ℝ) :=
  β*markedWeight β * (Real.sqrt m*(β-firstCenter k)) * ρ p / (2*firstCenter k)

/-- Leading energy shift of the active-row mode. -/
theorem first_diag (hm : 0 < m) (hp : 0 < p) (k : ℕ) (β : ℝ) :
    2*firstCoupling m p k * firstRatio m p k β =
      (ρ m)^2 * (β*(β-firstCenter k)*markedWeight β) := by
  calc
    _ = ((ρ m)^2 * (β*(β-firstCenter k)*markedWeight β)) *
        (Real.sqrt p*ρ p) * (Real.sqrt m*ρ m) := by
      unfold firstRatio firstCoupling
      have hn := (firstCenter_pos k).ne'
      field_simp
    _ = _ := by rw [sqrt_rho hp,sqrt_rho hm,mul_one,mul_one]

/-- After subtracting the new diagonal energy, only the error in
the row correction is multiplied by the dimensionless offset. -/
def rowRemainder (R : Finset (Label m)) (F : Finset (Vertex m)) (k : ℕ) (β : ℝ) :=
  remainder R F k β -
    ((β*(β-firstCenter k)*markedWeight β:ℝ):ℂ) • (outgoing R F β - indicator (rows R))

/-- An exact identity before any upper estimate, for the full Hamiltonian. -/
theorem Layout.detuned_equation (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : Near k β) (he : (m:ℝ)*γ = β) :
    shifted F γ (rowMode R F β) + (firstCoupling m R.card k:ℂ) • initialMode F β -
      ((2*firstCoupling m R.card k * firstRatio m R.card k β:ℝ):ℂ) • rowMode R F β =
    ((ρ R.card:ℂ)*(ρ m:ℂ)^3) • rowRemainder R F k β := by
  rw [h.return_equation hm hb.one_lt he,first_diag hm hp,rowMode,rowRemainder,outDefect]
  push_cast
  module

/-- The reverse residual once its diagonal part has been retained. -/
def rowLoss (m p k : ℕ) (β : ℝ) :=
  remainderCost m p k β + ((k:ℝ)+2) * |β-firstCenter k| * 2 * rowCap p k

/-- The residual tends to zero under ordinary convergence of the
dimensionless rate, without assuming the narrower tuning window. -/
theorem Layout.row_loss (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ‖rowRemainder R F k β‖ ≤ rowLoss m R.card k β := by
  rw [rowRemainder,rowLoss]
  refine (norm_sub_le _ _).trans (add_le_add (h.remainder_bound hm hb) ?_)
  rw [real_norm,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hb.bound (abs_nonneg _))
    hb.weight (abs_nonneg _) (by positivity)) (h.row_change hm hb)
    (norm_nonneg _) (by positivity)

/-- Common bound on the errors after both diagonal energies have been retained. -/
def firstRemainder (m p k : ℕ) (β : ℝ) := inCost m p k β + ρ p * rowLoss m p k β

/-- Detuned physical model valid uniformly in the mark placements. -/
theorem Layout.detuned_first (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : Near k β) (he : (m:ℝ)*γ = β) :
    Detuned (generator F γ) (-(m*γ)) (firstCoupling m R.card k) (firstRatio m R.card k β)
      ((ρ m)^3*firstRemainder m R.card k β) (initialMode F β) (rowMode R F β) := by
  have hi := h.in_bound hm hb
  have ho := mul_le_mul_of_nonneg_left (h.row_loss hm hb) (rho_pos hp).le
  have hc := pow_nonneg (rho_pos hm).le 3
  unfold Detuned firstRemainder
  rw [← shifted_eq,← shifted_eq,h.first_equation hm hp hb.one_lt he,h.detuned_equation hm hp hb he]
  constructor
  · rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hm),
      pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi.trans (le_add_of_nonneg_right
      ((mul_nonneg (rho_pos hp).le (norm_nonneg _)).trans ho))) hc
  · rw [norm_smul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (rho_pos hm),abs_of_pos (rho_pos hp),mul_comm (ρ R.card),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (ho.trans (le_add_of_nonneg_left
      ((mul_nonneg (rho_pos hm).le (norm_nonneg _)).trans hi))) hc

end Qatlib.Papers.WongMultimark16.Search.Physical
