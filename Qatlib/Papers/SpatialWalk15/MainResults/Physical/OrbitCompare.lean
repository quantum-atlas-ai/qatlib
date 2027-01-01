/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OrbitMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing the uniform coordinate in a transitive search test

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
variable {V : Type} [Fintype V] [DecidableEq V] {u v w i j : V} {G : SimpleGraph V}
variable {n k r m : ℕ} {γ t a b c d ε δ η σ : ℝ}
variable {H : Matrix V V ℂ} {ψ x y s : EuclideanSpace ℂ V}
variable {S : Finset V} {z : EuclideanSpace ℂ V} {w₀ : ℂ}


namespace Orbit

/-- Component of the common input orthogonal to the uniform vector. -/
def contrast (ψ : EuclideanSpace ℂ V) :=
  ψ - ⟪initial V,ψ⟫_ℂ • initial V

omit [DecidableEq V] in
/-- Uniform orthogonality implies zero coordinate sum. -/
theorem zero_sum (hn : 0 < Fintype.card V) (hy : ⟪initial V,y⟫_ℂ = 0) :
    ∑ j, y j = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at hy
  simp only [Pi.star_apply,initial_at,Complex.star_def,Complex.conj_ofReal,
    ← Finset.sum_mul] at hy
  exact (mul_eq_zero.mp hy).resolve_right (by exact_mod_cast (rho_pos hn).ne')

omit [DecidableEq V] in
/-- The discarded component is the constant term. -/
theorem contrast_sum (hn : 0 < Fintype.card V) (ψ : EuclideanSpace ℂ V) :
    ∑ j, contrast ψ j = 0 := by
  apply zero_sum hn
  rw [contrast,inner_sub_right,inner_smul_right,unit_inner (initial_norm hn),mul_one,sub_self]

omit [DecidableEq V] in
/-- A unit input has bounded contrast. -/
theorem contrast_norm (hn : 0 < Fintype.card V) (hx : ‖ψ‖ = 1) : ‖contrast ψ‖ ≤ 2 := by
  have hs := initial_norm hn
  have he := norm_inner_le_norm (𝕜 := ℂ) (initial V) ψ
  rw [hs,hx,mul_one] at he
  exact (norm_sub_le _ _).trans (by rw [norm_smul,hs,mul_one,hx]; linarith)

/-- Only the uniform readout and the contrast on exceptional coordinates
are needed to bound the response to any common input. -/
theorem compare (hn : 0 < Fintype.card V) (hx : ‖ψ‖ = 1) (hz : ‖z‖ = 1)
    (hs : S.card ≤ (Sᶜ).card) (hf : ∀ j ∈ Sᶜ, z j = w₀) :
    ‖⟪z,ψ⟫_ℂ‖^2 ≤ 2*‖⟪z,initial V⟫_ℂ‖^2 + 8*portion S (contrast ψ) := by
  have hu := flat_outside hz hs hf (contrast_sum hn ψ)
  have he := norm_inner_le_norm (𝕜 := ℂ) (initial V) ψ
  rw [initial_norm hn,hx,one_mul] at he
  have ht : ⟪z,ψ⟫_ℂ = ⟪initial V,ψ⟫_ℂ*⟪z,initial V⟫_ℂ + ⟪z,contrast ψ⟫_ℂ := by
    rw [contrast,inner_sub_right,inner_smul_right]
    ring
  rw [ht]
  refine (combine _ _).trans ?_
  rw [norm_mul,mul_pow]
  linarith [mul_le_of_le_one_left (sq_nonneg ‖⟪z,initial V⟫_ℂ‖)
    (pow_le_one₀ (n := 2) (norm_nonneg _) he)]

end Orbit

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
