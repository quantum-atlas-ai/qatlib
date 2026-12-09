/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockFourier
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier error of cyclic clock transport

A cyclic shift and evolution under the finite-difference clock of
[DiscreteClock22], Lemma 6, share the Fourier modes. In each mode,
the exact shift uses the signed mode angle while finite-difference
evolution uses its sine. Their difference gives a weighted cubic
phase-error bound without a smoothness assumption on the state.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N]

/-- The angle of a cyclic Fourier mode, using its centered integer representative. -/
noncomputable def clockAngle (k : ZMod N) : ℝ :=
  2 * Real.pi * (k.valMinAbs : ℝ) / (N : ℝ)

/-- Clock evolution with the positive sign in [DiscreteClock22], Eq. (51),
defined by exponentiating the eigenvalues in Eq. (94). -/
noncomputable def clockEvolve (δ t : ℝ) (u : ZMod N → ℂ) : ZMod N → ℂ :=
  zmodQFTInv (fun k => Complex.exp (Complex.I * ((t * clockFreq δ k : ℝ) : ℂ)) * zmodQFT u k)

/-- The choice of integer representative does not change the sine eigenvalue. -/
theorem clockFreq_angle (δ : ℝ) (k : ZMod N) :
    clockFreq δ k = Real.sin (clockAngle k) / δ := by
  unfold clockFreq clockAngle
  rw [ZMod.valMinAbs_def_pos]
  split
  · push_cast
    rfl
  · push_cast
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have h : 2 * Real.pi * ((k.val : ℝ) - (N : ℝ)) / (N : ℝ) =
        2 * Real.pi * (k.val : ℝ) / (N : ℝ) - 2 * Real.pi := by
      field_simp
    rw [h, Real.sin_sub_two_pi]

/-- The exact cyclic translation by an integer has a linear phase in Fourier space. -/
theorem transport_qft (u : ZMod N → ℂ) (m : ℤ) (k : ZMod N) :
    zmodQFT (fun j => u (j - (m : ZMod N))) k =
      Complex.exp (Complex.I * (((m : ℝ) * clockAngle k : ℝ) : ℂ)) * zmodQFT u k := by
  simp only [sub_eq_add_neg]
  rw [zmodQFT_comp_add]
  simp only [mul_neg, neg_neg]
  have hcast : k * (m : ZMod N) = ((k.valMinAbs * m : ℤ) : ZMod N) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  congr 1
  simp only [clockAngle]
  push_cast
  ring

private theorem phase_dist (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  let p := Complex.I * (y : ℂ)
  have h : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp p =
      Complex.exp p * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 1
    congr 1
    dsimp [p]
    push_cast
    ring
  change ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp p‖ ≤ _
  rw [h, norm_mul]
  have hp : ‖Complex.exp p‖ = 1 := by
    rw [Complex.norm_exp]
    simp [p, Complex.mul_re]
  rw [hp, one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

/-- The squared clock transport error is bounded by the sixth moment of
the signed angular Fourier distribution times m² / 36. This controls
the actual cyclic translation, including the grid seam. -/
theorem transport_error (u : ZMod N → ℂ) (m : ℤ) (δ : ℝ) (hδ : δ ≠ 0) :
    (∑ j, Complex.normSq (clockEvolve δ ((m : ℝ) * δ) u j - u (j - (m : ZMod N)))) ≤
      ∑ k, (|(m : ℝ)| * |clockAngle k| ^ 3 / 6) ^ 2 * Complex.normSq (zmodQFT u k) := by
  let e := fun j => clockEvolve δ ((m : ℝ) * δ) u j - u (j - (m : ZMod N))
  have hnorm : (∑ j, Complex.normSq (e j)) = ∑ k, Complex.normSq (zmodQFT e k) := by
    rw [← applyGate_zmodQFTGate]
    exact (sum_normSq_mulVec_of_mem_unitaryGroup (zmodQFTGate_unitary (NeZero.pos N)) e).symm
  have hsub (v w : ZMod N → ℂ) : zmodQFT (fun j => v j - w j) =
      fun k => zmodQFT v k - zmodQFT w k := by
    rw [← applyGate_zmodQFTGate, ← applyGate_zmodQFTGate, ← applyGate_zmodQFTGate]
    exact Matrix.mulVec_sub _ _ _
  change (∑ j, Complex.normSq (e j)) ≤ _
  rw [hnorm]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : zmodQFT e k =
      (Complex.exp (Complex.I * (((m : ℝ) * Real.sin (clockAngle k) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (((m : ℝ) * clockAngle k : ℝ) : ℂ))) * zmodQFT u k := by
    change zmodQFT (fun j => clockEvolve δ ((m : ℝ) * δ) u j - u (j - (m : ZMod N))) k = _
    rw [hsub, clockEvolve, zmodQFT_zmodQFTInv]
    change Complex.exp (Complex.I * ((m : ℝ) * δ * clockFreq δ k : ℝ)) * zmodQFT u k -
      zmodQFT (fun j => u (j - (m : ZMod N))) k = _
    rw [transport_qft, ← sub_mul, clockFreq_angle]
    have hc : (m : ℝ) * δ * (Real.sin (clockAngle k) / δ) =
        (m : ℝ) * Real.sin (clockAngle k) := by field_simp
    rw [hc]
  rw [he, Complex.normSq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  rw [Complex.normSq_eq_norm_sq]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
  apply (phase_dist _ _).trans
  rw [← mul_sub, abs_mul, abs_sub_comm]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le _) (abs_nonneg _)

end Qatlib.Papers.DiscreteClock22.MainResults
