/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TwoLevels
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy bounds in and outside the unresolved pair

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

/-- The two input rays give approximate null directions when the
unperturbed energy −1 is shifted to zero. -/
theorem ray_residual (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (ho : ‖⟪w,s⟫_ℂ‖ ≤ ε)
    (hb : ∀ x, ‖op H x‖ ≤ b*‖x‖) : ‖op (pairFrame H s w) s‖ ≤ ε+b := by
  rw [pair_apply,unit_inner hs,one_smul,sub_self,zero_sub]
  have he := hb s
  rw [hs,mul_one] at he
  refine (norm_sub_le _ _).trans (add_le_add ?_ he)
  rw [norm_neg,norm_smul,hw,mul_one]
  exact ho

/-- A small residual bounds the product of the eigenvalue and the
overlap with the approximate null direction. -/
theorem level_product (hh : H.IsHermitian) (hx : ‖x‖ = 1) (he : op H x = (a:ℂ) • x)
    (hs : ‖op H s‖ ≤ η) : |a| * ‖⟪s,x⟫_ℂ‖ ≤ η := by
  have hu := norm_inner_le_norm (𝕜 := ℂ) (op H s) x
  rw [test_hermitian hh,he,inner_smul_right,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,hx,mul_one] at hu
  exact hu.trans hs

/-- Every level in the low band is within twice the residual of zero. -/
theorem near_level (hh : (pairFrame H s w).IsHermitian) (hx : ‖x‖ = 1)
    (he : op (pairFrame H s w) x = (a:ℂ) • x) (ha : a ≤ 1/8)
    (hs : ‖op (pairFrame H s w) s‖ ≤ η) (hw : ‖op (pairFrame H s w) w‖ ≤ η)
    (hb : ‖op H x‖ ≤ 1/8) : |a| ≤ 2*η := by
  by_contra! hf
  have hg (u : EuclideanSpace ℂ V) (hu : ‖op (pairFrame H s w) u‖ ≤ η) :
      ‖⟪u,x⟫_ℂ‖ < 1/2 := by
    by_contra! hu'
    nlinarith [level_product hh hx he hu,abs_nonneg a]
  have h₁ := hg s hs
  have h₂ := hg w hw
  nlinarith [band_weight hx he hb ha,norm_nonneg ⟪s,x⟫_ℂ,norm_nonneg ⟪w,x⟫_ℂ]

/-- Every other level is close to the original bulk energy, which is
one in this shifted frame. -/
theorem other_level (hh : (pairFrame H s w).IsHermitian) (hx : ‖x‖ = 1)
    (he : op (pairFrame H s w) x = (a:ℂ) • x) (ha : 1/8 < a)
    (hs : ‖op (pairFrame H s w) s‖ ≤ η) (hw : ‖op (pairFrame H s w) w‖ ≤ η)
    (hu : ‖s‖ = 1) (hv : ‖w‖ = 1) (hb : ‖op H x‖ ≤ η) : |a-1| ≤ 17*η := by
  have hg (u : EuclideanSpace ℂ V) (h : ‖op (pairFrame H s w) u‖ ≤ η) :
      ‖⟪u,x⟫_ℂ‖ ≤ 8*η := by
    have hi := level_product hh hx he h
    nlinarith [le_abs_self a,norm_nonneg ⟪u,x⟫_ℂ]
  have hz : ((a-1:ℝ):ℂ) • x =
      -(⟪s,x⟫_ℂ • s + ⟪w,x⟫_ℂ • w + op H x) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,← he,pair_apply]
    abel
  have hh' := congrArg norm hz
  rw [scale_norm,hx,mul_one,norm_neg] at hh'
  rw [hh']
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hb).trans ?_)
  rw [norm_smul,norm_smul,hu,hv,mul_one,mul_one]
  linarith [hg s hs,hg w hw]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
