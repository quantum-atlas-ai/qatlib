/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexFirstResidual
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full two-stage physical transfer for the simplex algorithm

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

/-- The output state at the first switching time. -/
def first (u : Vertex m) (γ : ℝ) := walk (search u γ) (simplexTime1 m) (start m)

/-- First-stage phase, including the unmarked energy offset. -/
def phase₁ (m : ℕ) (γ : ℝ) := turn m γ (simplexTime1 m)

/-- Execute the physical switch without measuring or resetting the register. -/
def output (u : Vertex m) (γ : ℝ) := second u (first u γ)

/-- Total phase of the ideal final state. -/
def total_phase (m : ℕ) (γ : ℝ) := phase₁ m γ * phase₂ m

/-- Normalized state at the switching time. -/
theorem first_norm (hm : 0 < m) (u : Vertex m) (γ : ℝ) : ‖first u γ‖ = 1 :=
  (walk_norm (hermitian _ _) _ _).trans (start_norm hm)

/-- Normalized state at the final time. -/
theorem output_norm (hm : 0 < m) (u : Vertex m) (γ : ℝ) : ‖output u γ‖ = 1 :=
  (walk_norm (hermitian _ _) _ _).trans (first_norm hm u γ)

/-- First-stage transfer from the genuine uniform input. -/
theorem first_club (hm : 0 < m) (u : Vertex m) (h : allowed m γ c) :
    ‖first u γ - phase₁ m γ • club u.1‖ ≤ (7+23*Real.pi)*ρ m := by
  have he := endpoint γ (simplexTime1 m) (first_trial hm u h)
    (destination_distance hm u h.1 h.2.1)
  refine (propagate (hermitian u γ) _ (source_close hm u) he).trans ?_
  nlinarith [rho_le hm,rho_pos hm]

/-- First-stage transfer to the normalized blue superposition b in Fig. 3. -/
theorem first_blue (hm : 3 ≤ m) (u : Vertex m) (h : allowed m γ c) :
    ‖first u γ - phase₁ m γ • blue u‖ ≤ (9+23*Real.pi)*ρ m := by
  have he := endpoint γ (simplexTime1 m) (first_club (by omega) u h) (blue_error hm u)
  exact he.trans_eq (by ring)

/-- Unitary propagation of the entire first-stage error, including
the relative phase. The application of the second walk is coherent. -/
theorem transfer (hm : 0 < m) (u : Vertex m) (h : allowed m γ c) :
    ‖output u γ - total_phase m γ • ket u‖ ≤ (7+25*Real.pi)*ρ m := by
  have he : ‖second u (phase₁ m γ • club u.1) - total_phase m γ • ket u‖ ≤
      2*Real.pi*ρ m := by
    rw [map_smul,total_phase,mul_smul,← smul_sub,norm_smul,phase₁,turn_norm,one_mul]
    exact second_stage hm u
  exact (propagate (hermitian _ _) _ (first_club hm u h) he).trans_eq (by ring)

/-- Both formulas for the first jumping rate lead to this transfer. -/
theorem two_rates (hm : 3 ≤ m) (u : Vertex m) :
    ∀ γ : ℝ, (γ = gammaC1 m ∨ γ = 2/(m:ℝ)) →
      ‖first u γ - phase₁ m γ • blue u‖ ≤ (9+23*Real.pi)*ρ m ∧
      ‖output u γ - total_phase m γ • ket u‖ ≤ (7+25*Real.pi)*ρ m := by
  have hp : 0 < m := by omega
  rintro γ (rfl|rfl)
  · exact ⟨first_blue hm u (supplemental_rate hp),transfer hp u (supplemental_rate hp)⟩
  · exact ⟨first_blue hm u (leading_rate hp),transfer hp u (leading_rate hp)⟩

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
