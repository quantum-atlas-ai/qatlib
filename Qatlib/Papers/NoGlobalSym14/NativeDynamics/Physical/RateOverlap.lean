/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.RateBalance
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Small return amplitudes forced by high success

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Tuning

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {w : V} {γ t : ℝ}

/-- Unmarked output norm. -/
def miss (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (γ t : ℝ) :=
  Real.sqrt (1-success G w γ t)

/-- Orthogonal remainder after projecting a unit state onto one vertex. -/
theorem remainder (x : EuclideanSpace ℂ V) (hx : ‖x‖ = 1) (w : V) :
    ‖x - x w • ket w‖ = Real.sqrt (1-‖x w‖^2) := by
  have he : ‖x - x w • ket w‖^2 = 1-‖x w‖^2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),norm_smul,ket_norm,hx,
      inner_smul_left,Spectrum.read_at,RCLike.re_to_complex]
    rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

/-- Recover the marked contribution to an inner product, up to the
exact unmarked norm. -/
theorem slice (h : G.IsSRGWith n k l m) (hn : 0 < n) (w : V) (γ t : ℝ)
    (u : EuclideanSpace ℂ V) (hu : ‖u‖ = 1) :
    |‖⟪run G w γ t,u⟫_ℂ‖ - ‖run G w γ t w‖ * ‖u w‖| ≤ miss G w γ t := by
  let x := run G w γ t
  have hx : ‖x‖ = 1 := (walk_norm (generator_hermitian h w γ) t _).trans (initial_norm h hn)
  have hb := norm_inner_le_norm (𝕜 := ℂ) (x - x w • ket w) u
  rw [hu,mul_one,remainder x hx,inner_sub_left] at hb
  have he := (abs_norm_sub_norm_le _ _).trans hb
  rw [inner_smul_left,Spectrum.read_at,norm_mul,RCLike.norm_conj] at he
  rw [miss,laplacian h]
  exact he

/-- A unitary evolution preserves the inner product of two input states. -/
theorem invariant (h : G.IsSRGWith n k l m) (w : V) (γ t : ℝ) :
    ⟪run G w γ t,probe G w γ t⟫_ℂ = ⟪initial V,ket w⟫_ℂ := by
  let e : EuclideanSpace ℂ V →ₗᵢ[ℂ] EuclideanSpace ℂ V :=
    { (walk (generator G w γ) t).toLinearMap with
      norm_map' := walk_norm (generator_hermitian h w γ) t }
  exact e.inner_map_map _ _

/-- Small common bound for the two overlaps when the hit probability
is at least a quarter. -/
theorem returns (h : G.IsSRGWith n k l m) (hk : 0 < k) (hb : k+1 < n)
    (hm : 0 < m) (w : V) (γ t : ℝ) (ha : 1/2 ≤ ‖run G w γ t w‖) :
    ‖⟪initial V,run G w γ t⟫_ℂ‖ + ‖⟪partner G w n k m,probe G w γ t⟫_ℂ‖ ≤
      3*(ρ n + miss G w γ t) + 2*ρ k := by
  have hn : 0 < n := by omega
  have hs := initial_norm h hn
  have hx : ‖run G w γ t‖ = 1 := (walk_norm (generator_hermitian h w γ) t _).trans hs
  have hu : ‖probe G w γ t‖ = 1 := (walk_norm (generator_hermitian h w γ) t _).trans (ket_norm w)
  have h₀ := (abs_le.mp (slice h hn w γ t _ hs)).2
  rw [norm_inner_symm,initial_at h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hn)] at h₀
  have h₁ := (abs_le.mp (slice h hn w γ t _ hu)).1
  rw [invariant h,norm_inner_symm,Spectrum.read_at,initial_at h,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos hn)] at h₁
  have he := norm_inner_le_norm (𝕜:=ℂ) (partner G w n k m - ket w) (probe G w γ t)
  rw [hu,mul_one,inner_sub_left,Spectrum.read_at] at he
  have hh := (norm_sub_norm_le _ _).trans (he.trans (partner_close h hk hb hm w))
  have h₂ := mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ w).trans_eq hx) (rho_pos hn).le
  linarith only [h₀,h₁,hh,h₂,mul_le_mul_of_nonneg_right ha (norm_nonneg (probe G w γ t w))]

end Tuning

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
