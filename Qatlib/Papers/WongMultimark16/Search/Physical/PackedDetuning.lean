/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FigureSixB
public import Qatlib.Papers.WongMultimark16.Search.Physical.Readout
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The necessary scale for Figure 6b after the common energy shift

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

/-- Ratio of the diagonal mismatch to twice the coupling for the packed layout. -/
def fullRatio (m : ℕ) (γ : ℝ) := Real.sqrt m*(γ-1)/2

/-- Size of the neglected terms when retaining the detuning. -/
def fullRemainder (m : ℕ) (γ : ℝ) := 2*(ρ m)^2 + |γ-1| * ρ m * 2

/-- Full-clique detuning in energy units. -/
theorem full_diag (hm : 0 < m) (γ : ℝ) : 2*ρ m * fullRatio m γ = γ-1 := by
  unfold fullRatio
  linear_combination (γ-1)*sqrt_rho hm

/-- Projected input norm, including the one extra accepted vertex. -/
theorem full_input (hm : 0 < m) (hv : v.1 ≠ i) :
    ‖op (oracle (packed i v)) (start m)‖ ≤ ρ m + 2*(ρ m)^2 := by
  have h := (contract (packed i v) _).trans (flat_error hm)
  rw [map_sub] at h
  refine (norm_le_norm_sub_add _ (op (oracle (packed i v)) (flat m))).trans ?_
  rw [packed_flat hv] at h ⊢
  refine (add_le_add h (norm_add_le _ _)).trans_eq ?_
  rw [rho_norm hm,club_norm hm,rho2_norm,ket_norm]
  ring

/-- The detuned residual is uniformly bounded over the extra mark. -/
theorem full_detuned (hm : 0 < m) (hv : v.1 ≠ i) (γ : ℝ) :
    Detuned (generator (packed i v) γ) (-(m*γ)) (ρ m) (fullRatio m γ)
      (fullRemainder m γ) (flat m) (fullMode i) := by
  unfold Detuned fullRemainder
  rw [← shifted_eq,← shifted_eq,full_flat hv,full_return hm,full_diag hm]
  have hr := (rho_pos hm).le
  constructor
  · rw [rho2_norm,mul_comm 2]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans ?_) (sq_nonneg _)) (by positivity)
    rw [rho_norm hm,column_norm hm,ket_norm]
    linarith [rho_le hm]
  · have e : ((γ-1:ℝ):ℂ) • (club i - (ρ m:ℂ) • flat m) +
        (ρ m:ℂ)^2 • ((γ:ℂ) • column i - op (oracle (packed i v)) (column i)) -
        ((γ-1:ℝ):ℂ) • fullMode i =
        (ρ m:ℂ)^2 • (column i - op (oracle (packed i v)) (column i)) -
        ((γ-1:ℝ):ℂ) • ((ρ m:ℂ) • flat m) := by
      unfold fullMode
      push_cast
      module
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [rho2_norm,mul_comm 2]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (sq_nonneg _)
      linarith [column_norm hm i,contract (packed i v) (column i)]
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,rho_norm hm,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (flat_le hm) (by positivity)

end Qatlib.Papers.WongMultimark16.Search.Physical
