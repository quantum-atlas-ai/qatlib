/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.FullWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two overlaps in the finite avoided crossing

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open CubicSpectrum
variable {n : ℕ} {v w : JohnsonVertex n 3} {γ x y a b : ℝ} {ψ φ : Vec n 3}

/-- Exact amplitude balance obtained by testing an eigenstate against
the uniform input. It is independent of normalization and phase. -/
theorem overlap (hn : 6 ≤ n) (h : op (search w γ) ψ = (x:ℂ) • ψ) :
    |x-refEnergy n 3 γ| * ‖⟪start n 3,ψ⟫_ℂ‖ = ρ (n.choose 3) * ‖ψ w‖ := by
  have he := test_hermitian (shifted_hermitian (hermitian w γ) (refEnergy n 3 γ)) ψ
    (start n 3)
  rw [start_action hn,shifted_eval,h,← sub_smul,inner_neg_left,inner_smul_left,
    Complex.conj_ofReal,ket_inner,inner_smul_right,← Complex.ofReal_sub] at he
  have hnorm := congrArg norm he.symm
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos (Nat.choose_pos (by omega)))] at hnorm
  exact hnorm

/-- Which of the two overlaps is larger is determined by one energy
difference. Nonvanishing follows from the full adjacency identity. -/
theorem stronger (hn : 6 ≤ n) (hr : admissible n γ) (hx : x < -5/6)
    (h : op (search w γ) ψ = (x:ℂ) • ψ) (hne : ψ ≠ 0) :
    (|x-refEnergy n 3 γ| < ρ (n.choose 3) → ‖ψ w‖ < ‖⟪start n 3,ψ⟫_ℂ‖) ∧
    (ρ (n.choose 3) < |x-refEnergy n 3 γ| → ‖⟪start n 3,ψ⟫_ℂ‖ < ‖ψ w‖) := by
  have hz : 0 < ‖ψ w‖ := norm_pos_iff.mpr (fun hh => hne (detect hn hr hx h hh))
  have he := overlap hn h
  constructor
  · intro h₁
    exact lt_of_mul_lt_mul_left (by rw [he];exact mul_lt_mul_of_pos_right h₁ hz) (abs_nonneg _)
  · intro h₂
    exact lt_of_mul_lt_mul_left (by rw [he];exact mul_lt_mul_of_pos_right h₂ hz) (abs_nonneg _)

/-- The true comparison threshold is strictly bracketed by rational
numbers near 0.002487. -/
theorem threshold :
    248/100000 < ρ (Nat.choose 100 3) ∧ ρ (Nat.choose 100 3) < 249/100000 := by
  have hN : ((Nat.choose 100 3):ℝ) = 161700 := by
    have h := three_count (n:=100) (by decide)
    norm_num at h
    linarith
  have hs := rho_sq (Nat.choose 100 3)
  rw [hN] at hs
  have hp := rho_pos (Nat.choose_pos (by decide : 3 ≤ 100))
  constructor <;> nlinarith

/-- At the plotted rate the ground state favors the uniform input and
the first excitation favors the mark. Exact half-and-half weights in
both tests are impossible, even after rescaling either eigenvector. -/
theorem figure_weights (w : JohnsonVertex 100 3) :
    ∃ a b, lowest w (691/200000) a b ∧
      (∀ ψ : Vec 100 3, ψ ≠ 0 → op (search w (691/200000)) ψ = (a:ℂ) • ψ →
        ‖ψ w‖ < ‖⟪start 100 3,ψ⟫_ℂ‖) ∧
      (∀ ψ : Vec 100 3, ψ ≠ 0 → op (search w (691/200000)) ψ = (b:ℂ) • ψ →
        ‖⟪start 100 3,ψ⟫_ℂ‖ < ‖ψ w‖) := by
  obtain ⟨a,b,h,ha,ha',hb,hb'⟩ := figure_roots
  have href : refEnergy 100 3 (691/200000) = -1005405/1000000 := by
    norm_num [refEnergy,valency]
  refine ⟨a,b,promote (by decide) w figure_rate h,?_,?_⟩
  · intro ψ hne hψ
    apply (stronger (by decide) figure_rate (h.1.trans h.2.1) hψ hne).1
    rw [href,abs_lt]
    constructor <;> linarith [threshold.1]
  · intro ψ hne hψ
    apply (stronger (by decide) figure_rate h.2.1 hψ hne).2
    rw [href]
    exact lt_of_lt_of_le (by linarith [threshold.2]) (le_abs_self _)

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
