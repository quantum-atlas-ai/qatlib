/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Eigen
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy test at the uncorrected rate

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


omit [DecidableEq V] in
/-- Reflection through one summand of an orthogonal decomposition. -/
theorem flip_norm (hp : ⟪y,z⟫_ℂ = 0) : ‖y-z‖ = ‖y+z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),hp,map_zero]
  ring

/-- Reflect the measured state about the oracle direction before
testing the shifted energy residual. The cross terms cancel. -/
theorem reflected (hh : H.IsHermitian) (hp : ⟪y,z⟫_ℂ = 0)
    (hy : ⟪y,op H y⟫_ℂ = 0) :
    (⟪y-z,op H y - loss H z⟫_ℂ).re = (⟪z,loss H z⟫_ℂ).re := by
  have hx : (⟪y,op H z⟫_ℂ).re = (⟪z,op H y⟫_ℂ).re := by
    rw [← test_hermitian hh]
    exact inner_re_symm (𝕜 := ℂ) _ _
  simp only [loss,inner_sub_left,inner_sub_right,hy,hp,Complex.sub_re,Complex.zero_re]
  linarith

/-- A contraction makes the squared defect bounded by twice the form. -/
theorem contraction_cost (hk : ‖op H z‖ ≤ ‖z‖) :
    ‖loss H z‖^2 ≤ 2 * (⟪z,loss H z⟫_ℂ).re := by
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hk
  rw [loss,norm_sub_sq (𝕜 := ℂ),inner_sub_right,Complex.sub_re,inner_self_eq_norm_sq_to_K]
  change ‖z‖^2 - 2*(⟪z,op H z⟫_ℂ).re + ‖op H z‖^2 ≤
    2*(((‖z‖:ℂ)^2).re-(⟪z,op H z⟫_ℂ).re)
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  linarith

/-- For a loopless contraction the image of the marked component
must be small whenever the unit state has small energy residual at one. -/
theorem image_small (hh : H.IsHermitian) (hk : ‖op H z‖ ≤ ‖z‖)
    (hp : ⟪y,z⟫_ℂ = 0) (hy : ⟪y,op H y⟫_ℂ = 0) (hu : ‖y+z‖ = 1)
    (hr : ‖op H y - loss H z‖ ≤ η) :
    ‖op H y‖ ≤ η + Real.sqrt (2*η) := by
  have hb := norm_inner_le_norm (𝕜 := ℂ) (y-z) (op H y - loss H z)
  rw [flip_norm hp,hu,one_mul] at hb
  have he := (Complex.re_le_norm _).trans (hb.trans hr)
  rw [reflected hh hp hy] at he
  have hs : ‖loss H z‖ ≤ Real.sqrt (2*η) :=
    Real.le_sqrt_of_sq_le (by linarith [contraction_cost hk])
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hr hs)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
