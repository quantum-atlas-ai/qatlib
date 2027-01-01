/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Squared infidelity control for coherent transfers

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

omit [DecidableEq ι] in
/-- A distance estimate to any phase of a unit vector bounds the failure
probability by the square of the error. -/
theorem failure {z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (he : ‖u-z • v‖ ≤ ε) : |‖⟪v,u⟫_ℂ‖^2 - 1| ≤ ε^2 := by
  have hs := norm_sub_sq (𝕜:=ℂ) (z • v) u
  rw [norm_sub_rev,hu,norm_smul,hv,hz,RCLike.re_to_complex,inner_smul_left] at hs
  have hq := Complex.re_le_norm (⟪z • v,u⟫_ℂ)
  rw [inner_smul_left,norm_mul,RCLike.norm_conj,hz,one_mul] at hq
  have hp := norm_inner_le_norm (𝕜:=ℂ) v u
  rw [hu,hv,one_mul] at hp
  rw [abs_of_nonpos (sub_nonpos.mpr ((pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq
    (one_pow 2)))]
  nlinarith only [hs,hq,sq_nonneg (1-‖⟪v,u⟫_ℂ‖),pow_le_pow_left₀ (norm_nonneg _) he 2]

/-- Specialization to a single marked computational basis state. -/
theorem marked_failure {z : ℂ} (i : ι) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (he : ‖u-z • ket i‖ ≤ ε) : |‖u i‖^2-1| ≤ ε^2 := by
  have hf := failure hu (ket_norm i) hz he
  have hi : ⟪ket i,u⟫_ℂ = u i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp [ket_at,mul_ite]
  rwa [hi] at hf

end Qatlib.Papers.Connectivity14.MainResults.Physical
