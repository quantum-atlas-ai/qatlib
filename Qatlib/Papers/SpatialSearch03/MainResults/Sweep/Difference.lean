/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.SpectralMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact cancellation of the marking drive between two Fourier modes

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint spectral_weights_sum)

/-- The marked site fixes a phase for each Fourier mode. The zero
mode retains the original uniform coordinate. -/
def aligned (w : V n d) (v : QState (V n d)) (m : V n d) :=
  wave m w * Inner (mode m) v

/-- The phases preserve every individual magnitude. -/
theorem aligned_norm (w : V n d) (v : QState (V n d)) (m : V n d) :
    ‖aligned w v m‖ = mag v m := by
  rw [aligned,norm_mul,wave_unit,one_mul,mag]

/-- The marked potential acts identically on all aligned components. -/
theorem aligned_H (w : V n d) (b : ℝ) (v : QState (V n d)) (m : V n d) :
    aligned w (H b w *ᵥ v) m =
      ((b*energy m:ℝ):ℂ) * aligned w v m - v w * (Real.sqrt ((n:ℝ)^d):ℂ)⁻¹ := by
  have hz : wave m w * conj (mode m w) = (Real.sqrt ((n:ℝ)^d):ℂ)⁻¹ := by
    rw [mode_apply,map_mul,map_inv₀,Complex.conj_ofReal,mul_left_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,wave_unit]
    simp
  rw [aligned,aligned,mode_H,mul_sub,mul_left_comm _ (v w),hz,mul_left_comm]

/-- Exact derivative of a single aligned coordinate. -/
theorem aligned_deriv (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    (t : ℝ) (m : V n d) :
    HasDerivAt (fun u => aligned w (searchState w γ u) m)
      (-Complex.I * aligned w (H (γ t) w *ᵥ searchState w γ t) m) t := by
  have he := (component_deriv (mode m) (searchState_deriv w h t)).const_mul (wave m w)
  rw [inner_smul_state,mul_left_comm] at he
  exact he

/-- The operator comparing a coordinate with the uniform one after
removal of the marking phase. -/
def difference (w : V n d) (v : QState (V n d)) (m : V n d) :=
  aligned w v 0 - aligned w v m

/-- The oracle cancels exactly. Only the kinetic part of the
Hamiltonian can change the difference. -/
theorem difference_deriv (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    (t : ℝ) (m : V n d) :
    HasDerivAt (fun u => difference w (searchState w γ u) m)
      (Complex.I * ((γ t * energy m:ℝ):ℂ) * aligned w (searchState w γ t) m) t := by
  have he := (aligned_deriv w h t 0).sub (aligned_deriv w h t m)
  rw [aligned_H,aligned_H,energy_zero,mul_zero,Complex.ofReal_zero] at he
  convert he using 1
  · rfl
  · ring

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
