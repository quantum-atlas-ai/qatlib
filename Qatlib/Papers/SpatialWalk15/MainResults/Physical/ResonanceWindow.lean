/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PrintedLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corrected detuning window and clock

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

variable {δ : ℝ}

/-- First peak time for the detuned orthogonal model. -/
def reducedTime (n : ℕ) (δ : ℝ) := (Real.pi/2) / frequency n δ

/-- In the signed window the frequency is between ρ and 2ρ. -/
theorem frequency_window (hn : 0 < n) (hδ : |δ| ≤ ρ n) :
    ρ n ≤ frequency n δ ∧ frequency n δ ≤ 2*ρ n := by
  refine ⟨frequency_lower hn _,?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) hδ 2
  rw [sq_abs] at hh
  apply (sq_le_sq₀ (frequency_pos hn _).le (by have := rho_pos hn; positivity)).mp
  rw [frequency_sq]
  nlinarith [sq_nonneg δ]

/-- Search-scale lower and upper time bounds with absolute constants. -/
theorem reduced_clock (hn : 0 < n) (hδ : |δ| ≤ ρ n) :
    searchTime n / 2 ≤ reducedTime n δ ∧ reducedTime n δ ≤ searchTime n := by
  have ht : 0 ≤ searchTime n := by unfold searchTime; positivity
  have he : ρ n * searchTime n = Real.pi/2 := rho_clock hn
  obtain ⟨hl,hu⟩ := frequency_window hn hδ
  rw [reducedTime,le_div_iff₀ (frequency_pos hn δ),div_le_iff₀ (frequency_pos hn δ)]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_left hl ht]

/-- At the corrected clock the height of the transition is the contrast. -/
theorem reduced_peak (hn : 0 < n) (δ : ℝ) :
    ‖⟪ket 0,walk (reduced n δ) (reducedTime n δ) (ket 1)⟫_ℂ‖^2 = contrast n δ := by
  rw [reduced_probability hn,reducedTime,mul_div_cancel₀ _ (frequency_pos hn δ).ne',
    Real.sin_pi_div_two,one_pow,mul_one]

/-- Every signed detuning in the displayed window permits constant
success at the stated scale in the orthogonal model. -/
theorem window_success (hn : 0 < n) (hδ : |δ| ≤ ρ n) :
    4/5 ≤ ‖⟪ket 0,walk (reduced n δ) (reducedTime n δ) (ket 1)⟫_ℂ‖^2 := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) hδ 2
  rw [sq_abs] at hu
  have he := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)
  rw [rho_square hn] at he
  rw [reduced_peak hn,contrast,le_div_iff₀ (by positivity)]
  linarith

/-- The printed sign in equation 54 is impossible for any positive
scaled top eigenvalue, already for a half-width at most 1. -/
theorem equation_54 (hn : 0 < n) (ha : 0 < a) (hδ : |δ| ≤ ρ n) :
    ¬ (-1-δ ≤ a ∧ a ≤ -1+δ) := by
  intro he
  linarith [he.2,(abs_le.mp hδ).2,rho_le hn]

/-- A signed mismatch and a nonnegative half-width have different roles. -/
theorem signed_detuning (a b : ℝ) : |1-a| ≤ b ↔ 1-b ≤ a ∧ a ≤ 1+b := by
  rw [abs_le]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
