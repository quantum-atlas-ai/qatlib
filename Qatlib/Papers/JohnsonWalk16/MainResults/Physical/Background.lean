/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Whole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common estimate for the two earlier Johnson cases

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Background

variable {n k : ℕ} {w : JohnsonVertex n k} {γ : ℝ}

/-- Stopping time in units of the true vertex count, applicable to
the complete and triangular examples cited in Section 1. -/
def duration (n k : ℕ) := Real.pi / 2 * Real.sqrt (n.choose k)

/-- The finite Poisson equation away from the uniform component. -/
def solves (w : JohnsonVertex n k) (γ : ℝ) (f : ℕ → ℝ) : Prop :=
  f 0 = 1 ∧ ∀ v : JohnsonVertex n k,
    γ * (valency n k * f (exchangeDistance v w) - radial v w f) =
      (if v = w then 1 else 0) - (ρ (n.choose k))^2

/-- A radial solution is an exact partner for the uniform state in one
of the two shifted Hamiltonian equations. -/
theorem partner {f : ℕ → ℝ} (h : solves w γ f) :
    op (shifted (search w γ) (refEnergy n k γ)) (profile w f) =
      -((ρ (n.choose k):ℂ) • start n k) := by
  have he : profile w f w = 1 := by
    change (f (exchangeDistance w w):ℂ) = _
    rw [(zero_iff w w).mpr rfl,h.1,Complex.ofReal_one]
  rw [action,he,one_smul]
  ext v
  rw [PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,PiLp.smul_apply,
    PiLp.sub_apply,PiLp.smul_apply,act,ket_at,start_at]
  have hr := congrArg Complex.ofReal (h.2 v)
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,apply_ite Complex.ofReal,
    Complex.ofReal_zero,Complex.ofReal_one] at hr
  change (γ:ℂ)*((valency n k:ℂ)*(f (exchangeDistance v w):ℂ) - (radial v w f:ℂ)) - _ =
    -((ρ (n.choose k):ℂ)*(ρ (n.choose k):ℂ))
  rw [hr]
  ring

/-- Any such solution close to the marked ket yields a quantitative
failure bound on the original walk. -/
theorem guarantee (hn : 2*k ≤ n) {f : ℕ → ℝ} (h : solves w γ f) :
    |hit w γ (duration n k) - 1| ≤ (Real.pi+1)^2 * ‖profile w f - ket w‖^2 := by
  let t := duration n k
  let z := phase (refEnergy n k γ) t * Complex.I
  have hz : ‖z‖ = 1 := by rw [show z = _ * Complex.I from rfl,norm_mul,
    phase_norm,Complex.norm_I,one_mul]
  have ht : 0 ≤ t := by unfold t duration; positivity
  have hp := Nat.choose_pos (by omega : k ≤ n)
  have hd : ρ (n.choose k)*t = Real.pi/2 := rho_clock hp
  let e := ‖profile w f - ket w‖
  have h₀ : ‖op (search w γ) (start n k) - (refEnergy n k γ:ℂ) • start n k +
      (ρ (n.choose k):ℂ) • profile w f‖ ≤ ρ (n.choose k)*e := by
    rw [← shifted_eval,start_action hn,neg_add_eq_sub,← smul_sub,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (rho_pos hp)]
  have h₁ : ‖op (search w γ) (profile w f) - (refEnergy n k γ:ℂ) • profile w f +
      (ρ (n.choose k):ℂ) • start n k‖ ≤ ρ (n.choose k)*e := by
    rw [← shifted_eval,partner h,neg_add_cancel,norm_zero]
    exact mul_nonneg (rho_pos hp).le (norm_nonneg _)
  have he := exchange (hermitian w γ) ht hd h₀ h₁
  have hc : ‖walk (search w γ) t (start n k) - z • ket w‖ ≤ (Real.pi+1)*e := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z • profile w f) _).trans ?_
    rw [← smul_sub,norm_smul,hz,one_mul]
    refine (add_le_add_left he e).trans_eq ?_
    linear_combination 2 * e * hd
  have hu := (walk_norm (hermitian w γ) t (start n k)).trans (start_norm (by omega))
  rw [← mul_pow]
  exact marked_failure w hu hz hc

end Background

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
