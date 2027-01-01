/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FullClique
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite errors for search with a completely marked clique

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

/-- Uniform residual bound for the two approximately resonant states. -/
def fullResidual (m : ℕ) (γ : ℝ) := 3*|γ-1| + (ρ m)^2*(|γ|+3)

/-- Total amplitude error after a single pulse. -/
def fullError (m : ℕ) (γ : ℝ) :=
  (ρ m)^2 + 2*(Real.pi/2 * Real.sqrt m)*fullResidual m γ + (ρ m)^2

/-- Multiply a norm estimate by one power of the uniform amplitude. -/
theorem rho_norm (hm : 0 < m) (x : Vec m) :
    ‖(ρ m:ℂ) • x‖ = ρ m * ‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hm)]

/-- Multiply a norm estimate by the uniform probability. -/
theorem rho2_norm (m : ℕ) (x : Vec m) :
    ‖(ρ m:ℂ)^2 • x‖ = (ρ m)^2 * ‖x‖ := by
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- The corrected endpoint is within 1/M of the full clique state. -/
theorem full_target (hm : 0 < m) (i : Label m) :
    ‖fullMode i - club i‖ = (ρ m)^2 := by
  rw [fullMode,add_sub_cancel_left,rho2_norm,column_norm hm,mul_one]

/-- The initial defect is at most 2/M. -/
theorem full_first_bound (hm : 0 < m) (hv : v.1 ≠ i) (γ : ℝ) :
    ‖shifted (packed i v) γ (flat m) + (ρ m:ℂ) • fullMode i‖ ≤ fullResidual m γ := by
  rw [full_flat hv,rho2_norm,fullResidual]
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans ?_) (sq_nonneg _))
  rw [rho_norm hm,column_norm hm,ket_norm]
  linarith [rho_le hm,abs_nonneg γ]

/-- The second defect only accumulates a first-order error in γ−1. -/
theorem full_return_bound (hm : 0 < m) (i : Label m) (v : Vertex m) (γ : ℝ) :
    ‖shifted (packed i v) γ (fullMode i) + (ρ m:ℂ) • flat m‖ ≤ fullResidual m γ := by
  rw [full_return hm,fullResidual]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm 3]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    rw [club_norm hm,rho_norm hm]
    linarith [mul_le_mul (rho_le hm) (flat_le hm) (norm_nonneg _) zero_le_one]
  · rw [rho2_norm]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (sq_nonneg _)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,column_norm hm]
    linarith [contract (packed i v) (column i),column_norm hm i]

/-- Physical transfer at the time of Table 2, with the common energy included. -/
theorem full_pulse (hm : 0 < m) (hv : v.1 ≠ i) (γ : ℝ) :
    ‖walk (generator (packed i v) γ) (Real.pi/2 * Real.sqrt m) (start m) -
      turn m γ (Real.pi/2 * Real.sqrt m) • club i‖ ≤ fullError m γ :=
  approximate_transfer (by positivity) (rho_clock hm)
    (full_first_bound hm hv γ) (full_return_bound hm i v γ)
    (flat_error hm) (full_target hm i).le

/-- The original, unconditioned success probability for Figure 6b. -/
theorem full_measure (hm : 0 < m) (hv : v.1 ≠ i) (γ : ℝ) :
    |chance (packed i v)
      (walk (generator (packed i v) γ) (Real.pi/2 * Real.sqrt m) (start m)) - 1| ≤
      2*fullError m γ :=
  measured (turn_norm _ _ _) ((walk_norm (generator_hermitian _ _) _ _).trans
    (start_norm hm)) (club_norm hm i) (packed_certain hm i v) (full_pulse hm hv γ)

end Qatlib.Papers.WongMultimark16.Search.Physical
