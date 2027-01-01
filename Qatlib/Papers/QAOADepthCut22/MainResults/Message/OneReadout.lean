/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.OneMoments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One-layer readout and a normalization regression

Reduce the sine in Eq. (3.8) to the difference of two spin products.
At D = 1 and β = γ = π/8 the normalized cut fraction is 3/4.
The previous transcription of the prefactor would exceed one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

namespace OneLayer


private theorem phase_sine (x y : Bool) (u v : Bool) (γ : ℝ) (D : ℕ) :
    (Real.sin (γ * (sgn x y - sgn u v) / Real.sqrt D) : ℂ) =
      (zz x y - zz u v) * (Real.sin (2*γ/Real.sqrt D) : ℂ) / 2 := by
  have he : γ * (-1 - 1) / Real.sqrt D = -(2*γ/Real.sqrt D) := by ring
  have he' : γ * (1 - -1) / Real.sqrt D = 2*γ/Real.sqrt D := by ring
  unfold zz sgn
  split <;> split <;> simp only [he,he',Real.sin_neg,Complex.ofReal_neg,Complex.ofReal_one,
    sub_self,mul_zero,zero_div,Real.sin_zero,Complex.ofReal_zero] <;> ring

theorem sine (a b : Bits 1) (γ : ℝ) (D : ℕ) :
    (Real.sin (dot (Gamma (angle γ)) a b / Real.sqrt D) : ℂ) =
      (zz (a (left 0)) (b (left 0)) - zz (a (right 0)) (b (right 0))) *
        (Real.sin (2*γ/Real.sqrt D) : ℂ) / 2 := by
  rw [dot_layers,Fintype.sum_unique]
  exact phase_sine _ _ _ _ γ D

private theorem central (w : Bits 1 → ℂ) (i : Pos 1) :
    ∑ a, ∑ b, zz (a (middle 1)) (b (middle 1)) * w a * w b * zz (a i) (b i) =
      (moment w (middle 1) i)^2 := by
  simp only [moment,pow_two,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show ∀ x y z t : ℂ, x * y * z * t = x*t*y*z from fun _ _ _ _ => by ring,zz_cross]
  ring

theorem value (β γ : ℝ) (D : ℕ) :
    nuPF (angle β) (angle γ) D =
      (Real.sqrt D : ℂ)/2 * (Real.sin (4*β) : ℂ) *
        (Real.sin (2*γ/Real.sqrt D) : ℂ) * damping γ D := by
  let w := mass β γ D
  have he : nuPF (angle β) (angle γ) D =
      (Complex.I * (Real.sqrt D : ℂ)/2) *
      ((moment w (middle 1) (left 0))^2 - (moment w (middle 1) (right 0))^2) *
        (Real.sin (2*γ/Real.sqrt D) : ℂ)/2 := by
    rw [← central,← central,finite_readout]
    simp only [sine,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold w mass
    ring
  rw [he,outer_positive,outer_negative,show (4:ℝ)*β = 2*(2*β) by ring,
    Real.sin_two_mul (2*β),Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Concrete exact value for a two-regular graph, under the paper's
scaled cost-angle convention. -/
theorem quarter :
    nuPF (angle (Real.pi/8)) (angle (Real.pi/8)) 1 = 1/4 := by
  rw [value,damping,show (4:ℝ)*(Real.pi/8) = Real.pi/2 by ring,
    show (2:ℝ)*(Real.pi/8) = Real.pi/4 by ring,Nat.cast_one,Real.sqrt_one,div_one,
    Real.sin_pi_div_two,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [pow_one,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring_nf
  rw [hs]
  norm_num

/-- The correct cut fraction and the impossible fraction obtained by
replacing the printed prefactor by i times √(2D). -/
theorem transcription_check :
    let ν := nuPF (angle (Real.pi/8)) (angle (Real.pi/8)) 1
    (1:ℝ)/2 + ν.re = 3/4 ∧ 1 < 1/2 + 2 * Real.sqrt 2 * ν.re := by
  rw [quarter]
  norm_num
  have h : (1:ℝ) < Real.sqrt 2 := by
    nlinarith only [Real.sqrt_nonneg (2:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith

end OneLayer

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
