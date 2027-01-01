/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexCorrector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform bounds on both first-stage trial vectors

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

/-- Bounds on all three correction coefficients. -/
theorem coefficients (hl : 0 ≤ c) (hh : c ≤ 1) :
    |coeff c| ≤ 2 ∧ |1+coeff c*(c-1)| ≤ 3 ∧ |coeff c-1| ≤ 3 := by
  have h : |coeff c| ≤ 2 := by rw [abs_le]; unfold coeff; constructor <;> linarith
  have hz : |c-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  refine ⟨h,?_,?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    linarith [mul_le_mul h hz (abs_nonneg _) (by norm_num)]
  · exact (abs_sub _ _).trans (by rw [abs_one]; linarith)

/-- Exact size of the first correction. -/
theorem source_distance (hm : 0 < m) (u : Vertex m) :
    ‖source u - flat m‖ = (ρ m)^2 := by
  rw [source,add_sub_cancel_left,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos hm),ket_norm,mul_one]

/-- Physical input to trial input. -/
theorem source_close (hm : 0 < m) (u : Vertex m) :
    ‖start m - source u‖ ≤ 2*(ρ m)^2 := by
  have hs := source_distance hm u
  rw [norm_sub_rev] at hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flat m) _).trans ?_
  linarith [flat_error hm]

/-- Size of the trial output correction. -/
theorem destination_distance (hm : 0 < m) (u : Vertex m) (hl : 0 ≤ c) (hh : c ≤ 1) :
    ‖destination u c - club u.1‖ ≤ 5*ρ m := by
  rw [destination,add_sub_right_comm,add_sub_right_comm,add_sub_right_comm,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  have hs := norm_add_le ((ρ m:ℂ) • ket u) ((ρ m:ℂ)^2 • column u.1)
  have hp := rho_pos hm
  simp only [norm_smul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,ket_norm,column_norm hm,mul_one] at hs ⊢
  have h₂ : (ρ m)^2 ≤ ρ m := by nlinarith [rho_le hm]
  have h₃ : (ρ m)^3 ≤ ρ m := by nlinarith [mul_le_mul_of_nonneg_right h₂ hp.le]
  linarith [mul_le_mul_of_nonneg_right (coefficients hl hh).1 (pow_nonneg hp.le 3)]

/-- Common norm bound used to convert the small coupling mismatch. -/
theorem trial_bounds (hm : 0 < m) (u : Vertex m) (hl : 0 ≤ c) (hh : c ≤ 1) :
    ‖source u‖ ≤ 6 ∧ ‖destination u c‖ ≤ 6 := by
  constructor
  · have hs := norm_le_norm_sub_add (source u) (flat m)
    rw [source_distance hm] at hs
    nlinarith [flat_le hm,rho_le hm,rho_pos hm]
  · have hs := norm_le_norm_sub_add (destination u c) (club u.1)
    rw [club_norm hm] at hs
    linarith [destination_distance hm u hl hh,rho_le hm]

/-- Norm bounds on the two error vectors after cancellation. -/
theorem errors (hm : 0 < m) (u : Vertex m) (hl : 0 ≤ c) (hh : c ≤ 1) :
    ‖correction u c‖ ≤ 4 ∧ ‖remainder u c‖ ≤ 6 := by
  obtain ⟨ha,hb,hc⟩ := coefficients hl hh
  constructor
  · rw [correction]
    refine (norm_add_le _ _).trans ?_
    have he := norm_sub_le (club u.2.val) (column u.1)
    rw [club_norm hm,column_norm hm] at he
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,club_norm hm,mul_one]
    linarith
  · rw [remainder]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,ket_norm,mul_one]
    linarith

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
