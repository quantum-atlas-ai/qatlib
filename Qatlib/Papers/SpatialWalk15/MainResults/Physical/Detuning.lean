/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Reflection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed-rate obstruction without a spectral-gap assumption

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


/-- Scaling the generator has the same effect as scaling the clock. -/
theorem reparametrize (H : Matrix V V ℂ) (σ t : ℝ) :
    walk ((σ:ℂ) • H) t = walk H (σ*t) := by
  unfold walk HamiltonianEvolution
  rw [← mul_smul,Complex.ofReal_mul]
  congr 3
  ring

/-- Energy residual of the physical state for the uncorrected Hamiltonian. -/
theorem fixed_residual (hh : H.IsHermitian) (hs : op H s = s) (hw : ‖w‖ = 1) (t : ℝ) :
    ‖op (shifted (plusOracle H 1 w) 1) (walk (plusOracle H 1 w) t s)‖ = ‖⟪w,s⟫_ℂ‖ := by
  rw [conserved (oracle_hermitian hh _ _),shifted_eval,apply_plus,hs,Complex.ofReal_one,
    one_smul,add_sub_cancel_left,norm_smul,hw,mul_one]

/-- The residual isolates the cost of the component outside the marked ray. -/
theorem split_residual (H : Matrix V V ℂ) (w x : EuclideanSpace ℂ V) :
    op H (⟪w,x⟫_ℂ • w) - loss H (x-⟪w,x⟫_ℂ • w) =
      op (shifted (plusOracle H 1 w) 1) x := by
  rw [shifted_eval,apply_plus,Complex.ofReal_one,one_smul,one_smul,loss,map_sub]
  abel

/-- At unit multiplier the amplitude is uniformly small when the return
at the marked site is zero and the one-step outgoing norm stays large. -/
theorem fixed_amplitude (hh : H.IsHermitian) (hk : ∀ x, ‖op H x‖ ≤ ‖x‖)
    (hs : ‖s‖ = 1) (he : op H s = s) (hw : ‖w‖ = 1) (hd : ⟪w,op H w⟫_ℂ = 0)
    (t σ : ℝ) :
    ‖⟪w,walk ((σ:ℂ) • plusOracle H 1 w) t s⟫_ℂ‖ * ‖op H w‖ ≤
      ‖⟪w,s⟫_ℂ‖ + Real.sqrt (2*‖⟪w,s⟫_ℂ‖) := by
  rw [reparametrize]
  let x := walk (plusOracle H 1 w) (σ*t) s
  let y := ⟪w,x⟫_ℂ • w
  have ho := oracle_hermitian hh 1 w
  have hp : ⟪y,x-y⟫_ℂ = 0 := by
    unfold y
    rw [inner_smul_left,inner_sub_right,inner_smul_right,unit_inner hw,mul_one,sub_self,mul_zero]
  have hy : ⟪y,op H y⟫_ℂ = 0 := by
    unfold y
    rw [map_smul,inner_smul_left,inner_smul_right,hd,mul_zero,mul_zero]
  have hu : ‖y+(x-y)‖ = 1 := by rw [add_sub_cancel,walk_norm ho,hs]
  have hr : ‖op H y - loss H (x-y)‖ ≤ ‖⟪w,s⟫_ℂ‖ := by
    rw [split_residual]
    exact (fixed_residual hh he hw _).le
  have ht := image_small hh (hk _) hp hy hu hr
  unfold y at ht
  rw [map_smul,norm_smul] at ht
  exact ht

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
