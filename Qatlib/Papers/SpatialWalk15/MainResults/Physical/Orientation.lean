/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Coupling
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exchange estimate for either sign of the generator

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


/-- The two sign choices only change the terminal phase in the
resonant calculation. -/
theorem signed_exchange (hh : H.IsHermitian) (hσ : |σ| = 1) (ht : 0 ≤ t)
    (hd : δ*t = Real.pi/2)
    (hx : ‖op H x - (a:ℂ) • x - (δ:ℂ) • y‖ ≤ η)
    (hy : ‖op H y - (a:ℂ) • y - (δ:ℂ) • x‖ ≤ η) :
    ∃ r : ℂ, ‖r‖ = 1 ∧
      ‖walk ((σ:ℂ) • H) t x - r • y‖ ≤ 2*t*η := by
  have hH := hh.smul (show IsSelfAdjoint (σ:ℂ) from Complex.conj_ofReal σ)
  have h₂ : (σ:ℂ)^2 = 1 := by
    have he : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    exact_mod_cast he
  have h₁ : ‖op ((σ:ℂ) • H) x - ((σ*a:ℝ):ℂ) • x + (δ:ℂ) • (-(σ:ℂ) • y)‖ ≤ η := by
    have he : op ((σ:ℂ) • H) x - ((σ*a:ℝ):ℂ) • x + (δ:ℂ) • (-(σ:ℂ) • y) =
        (σ:ℂ) • (op H x - (a:ℂ) • x - (δ:ℂ) • y) := by
      rw [map_smul,_root_.smul_apply,Complex.ofReal_mul]
      module
    rwa [he,scale_norm,hσ,one_mul]
  have h₃ : ‖op ((σ:ℂ) • H) (-(σ:ℂ) • y) - ((σ*a:ℝ):ℂ) • (-(σ:ℂ) • y) +
      (δ:ℂ) • x‖ ≤ η := by
    have he : op ((σ:ℂ) • H) (-(σ:ℂ) • y) - ((σ*a:ℝ):ℂ) • (-(σ:ℂ) • y) +
        (δ:ℂ) • x = -(op H y - (a:ℂ) • y - (δ:ℂ) • x) := by
      rw [map_smul,map_smul,_root_.smul_apply,Complex.ofReal_mul]
      calc
        _ = -((σ:ℂ)^2 • (op H y - (a:ℂ) • y)) + (δ:ℂ) • x := by module
        _ = _ := by rw [h₂,one_smul]; module
    rwa [he,norm_neg]
  have hv := exchange hH ht hd h₁ h₃
  rw [← mul_smul] at hv
  exact ⟨_,by rw [norm_mul,norm_mul,phase_norm,Complex.norm_I,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,hσ,one_mul,one_mul],hv⟩

omit [DecidableEq V] in
/-- Variation in the measured overlap when the state is close up to phase. -/
theorem read_error {α : ℂ} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : ‖α‖ = 1) (he : ‖x-α • y‖ ≤ η) :
    |‖⟪w,x⟫_ℂ‖^2 - ‖⟪w,y⟫_ℂ‖^2| ≤ 2*η := by
  have hv := norm_inner_le_norm (𝕜 := ℂ) w (x-α • y)
  rw [inner_sub_right] at hv
  have ht := (abs_norm_sub_norm_le _ _).trans hv
  have hu := norm_inner_le_norm (𝕜 := ℂ) w x
  have hz := norm_inner_le_norm (𝕜 := ℂ) w y
  rw [hw,hx,one_mul] at hu
  rw [hw,hy,one_mul] at hz
  rw [hw,one_mul,inner_smul_right,norm_mul,ha,one_mul] at ht
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) (ht.trans he) (abs_nonneg _) (by norm_num)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
