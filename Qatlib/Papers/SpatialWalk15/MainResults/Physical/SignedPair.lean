/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Unmarked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two signed combinations in equation (3)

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Symmetric or antisymmetric combination, with constant normalization. -/
def signedPair (x y : EuclideanSpace ℂ V) (σ : ℝ) :=
  (ρ 2:ℂ) • (x + (σ:ℂ) • y)

/-- The target vector in the paper's display. -/
def printedState (i : V) (σ : ℝ) := signedPair (ket i) (unmarked i) σ

/-- Unit norm for the two signs in the display. -/
theorem printed_unit (i : V) (h : ρ (Fintype.card V) < 1) (hσ : |σ| = 1) :
    ‖printedState i σ‖ = 1 := by
  have hp := rho_pos (by decide : 0 < 2)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [printedState,signedPair,scale_norm,abs_of_pos hp,mul_pow,
    norm_add_sq (𝕜 := ℂ),inner_smul_right,unmarked_off,mul_zero,map_zero,
    ket_norm,scale_norm,hσ,unmarked_unit i h,rho_sq]
  norm_num

omit [DecidableEq V] in
/-- Stability of equal-weight combinations under perturbation of the rays. -/
theorem signed_close (hx : ‖x-u‖ ≤ a) (hy : ‖y-v‖ ≤ b) (hσ : |σ| = 1) :
    ‖signedPair x y σ - signedPair u v σ‖ ≤ a+b := by
  rw [signedPair,signedPair,← smul_sub,scale_norm,abs_of_pos (rho_pos (by decide : 0 < 2))]
  refine (mul_le_of_le_one_left (norm_nonneg _) (rho_le (by decide : 0 < 2))).trans ?_
  rw [add_sub_add_comm,← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add hx ?_)
  rwa [scale_norm,hσ,one_mul]

/-- The residuals of the two combinations use opposite energy signs. -/
theorem signed_residual (hx : ‖op H x + (a:ℂ) • y‖ ≤ η)
    (hy : ‖op H y + (a:ℂ) • x‖ ≤ η) (hσ : |σ| = 1) :
    ‖op (shifted H (-σ*a)) (signedPair x y σ)‖ ≤ 2*η := by
  have h₂ : (σ:ℂ)^2 = 1 := by
    have he : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    exact_mod_cast he
  have he : op (shifted H (-σ*a)) (signedPair x y σ) =
      signedPair (op H x + (a:ℂ) • y) (op H y + (a:ℂ) • x) σ := by
    rw [shifted_eval,signedPair,signedPair,map_smul,map_add,map_smul,
      Complex.ofReal_mul,Complex.ofReal_neg]
    calc
      _ = (ρ 2:ℂ) • (op H x + (σ:ℂ) • op H y + (σ:ℂ) • (a:ℂ) • x +
          (σ:ℂ)^2 • (a:ℂ) • y) := by module
      _ = _ := by rw [h₂,one_smul]; module
  rw [he,signedPair,scale_norm,abs_of_pos (rho_pos (by decide : 0 < 2))]
  refine (mul_le_of_le_one_left (norm_nonneg _) (rho_le (by decide : 0 < 2))).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [scale_norm,hσ,one_mul]
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
