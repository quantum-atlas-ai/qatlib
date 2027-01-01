/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inverse square-root scales for regular cliques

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

/-- Amplitude of a single vertex in a normalized m-clique. -/
def ρ (m : ℕ) : ℝ := (Real.sqrt m)⁻¹

/-- Positive normalization for every nonempty clique. -/
theorem rho_pos (hm : 0 < m) : 0 < ρ m := by unfold ρ; positivity

/-- The inverse square-root scale never exceeds one. -/
theorem rho_le (hm : 0 < m) : ρ m ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (by exact_mod_cast hm)

/-- The uniform vertex probabilities sum to one. -/
theorem rho_square (hm : 0 < m) : (m:ℝ)*(ρ m)^2 = 1 := by
  rw [ρ, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

/-- Squared amplitude in the alternative form used in the two
critical jumping rates. -/
theorem rho_sq (m : ℕ) : (ρ m)^2 = 1/(m:ℝ) := by
  rw [ρ, inv_pow, Real.sq_sqrt (by positivity),one_div]

/-- Cancel two amplitude factors against the clique size. -/
theorem rho_complex (hm : 0 < m) : (m:ℂ)*(ρ m:ℂ)^2 = 1 := by
  exact_mod_cast rho_square hm

/-- Exact resonance time for an exchange at rate ρ. -/
theorem rho_clock (hm : 0 < m) :
    ρ m * (Real.pi / 2 * Real.sqrt m) = Real.pi/2 := by
  rw [ρ, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

/-- Uniform amplitudes tend to zero as the clique size grows. -/
theorem rho_limit : Tendsto ρ atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

end Qatlib.Papers.Connectivity14.MainResults.Physical
