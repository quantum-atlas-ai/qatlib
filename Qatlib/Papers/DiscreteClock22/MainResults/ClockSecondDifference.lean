/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockTransport
public import Qatlib.Foundations.Operator.Norms.PhaseGeometry.PhaseTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport controlled by a cyclic second difference

The Fourier error of [DiscreteClock22], Lemma 6 can be bounded in the
position register by a second difference of the sampled wave packet.
This estimate tracks the size of the mesh and counts its seam in the
same cyclic difference as every other point.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase arc_le_chord)

variable {N : ℕ} [NeZero N]

/-- The size of a centered frequency is its shortest distance to zero on the cyclic grid. -/
theorem clock_abs_index (k : ZMod N) : k.valMinAbs.natAbs = min k.val (N - k.val) := by
  have hk := ZMod.val_lt k
  rw [ZMod.valMinAbs_def_pos]
  split <;> omega

/-- Every centered phase angle lies within one closed half turn of zero. -/
theorem angle_le_pi (k : ZMod N) : |clockAngle k| ≤ Real.pi := by
  have hin : 2 * k.valMinAbs.natAbs ≤ N := by
    rw [ZMod.valMinAbs_def_pos]
    have hv := ZMod.val_lt k
    split <;> omega
  have hz : (2 : ℤ) * |k.valMinAbs| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hin
  have hr : (2 : ℝ) * |(k.valMinAbs : ℝ)| ≤ (N : ℝ) := by
    exact_mod_cast hz
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold clockAngle
  rw [abs_div, abs_of_pos hN, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ hN).mpr
  nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]

private theorem cubic_phase_le {t : ℝ} (ht : |t| ≤ Real.pi) :
    |t| ^ 3 / 6 ≤ (Real.pi ^ 3 / 24) * ‖phase t - 1‖ ^ 2 := by
  have hc := arc_le_chord t ht
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
  calc
    _ = |t| * |t| ^ 2 / 6 := by ring
    _ ≤ Real.pi * |t| ^ 2 / 6 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (by norm_num)
    _ ≤ Real.pi * (((Real.pi / 2) * ‖phase t - 1‖) ^ 2) / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) (by norm_num)
    _ = _ := by ring

/-- The second backward difference, with both shifts computed cyclically. -/
def clockSecond (u : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  (u (j - 1 - 1) - u (j - 1)) - (u (j - 1) - u j)

/-- The cyclic second difference is a squared one-step phase difference in Fourier space. -/
theorem second_qft (u : ZMod N → ℂ) (k : ZMod N) :
    zmodQFT (clockSecond u) k = (phase (clockAngle k) - 1) ^ 2 * zmodQFT u k := by
  let D (v : ZMod N → ℂ) := fun j => v (j - 1) - v j
  have hsub (a b : ZMod N → ℂ) : zmodQFT (fun j => a j - b j) =
      fun k => zmodQFT a k - zmodQFT b k := by
    rw [← applyGate_zmodQFTGate, ← applyGate_zmodQFTGate, ← applyGate_zmodQFTGate]
    exact Matrix.mulVec_sub _ _ _
  have hD (v : ZMod N → ℂ) :
      zmodQFT (D v) k = (phase (clockAngle k) - 1) * zmodQFT v k := by
    dsimp only [D]
    rw [hsub]
    simpa only [Int.cast_one, one_mul, sub_mul, phase] using
      congrArg (fun z => z - zmodQFT v k) (transport_qft v 1 k)
  change zmodQFT (D (D u)) k = _
  rw [hD, hD, pow_two, mul_assoc]

/-- The Fourier moment used in the transport error bound is controlled
by the norm of the cyclic second difference in the position register. -/
theorem spectral_second_bound (u : ZMod N → ℂ) (m : ℤ) :
    (∑ k, (|(m : ℝ)| * |clockAngle k| ^ 3 / 6) ^ 2 *
      Complex.normSq (zmodQFT u k)) ≤
      (|(m : ℝ)| * (Real.pi ^ 3 / 24)) ^ 2 * ∑ j, Complex.normSq (clockSecond u j) := by
  have hnorm : (∑ j, Complex.normSq (clockSecond u j)) =
      ∑ k, Complex.normSq (zmodQFT (clockSecond u) k) := by
    rw [← applyGate_zmodQFTGate]
    exact (sum_normSq_mulVec_of_mem_unitaryGroup (zmodQFTGate_unitary (NeZero.pos N)) _).symm
  rw [hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [second_qft, Complex.normSq_mul, Complex.normSq_eq_norm_sq ((phase (clockAngle k) - 1) ^ 2),
    norm_pow, ← mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cubic_phase_le (angle_le_pi k)) (abs_nonneg _)

/-- The squared transport error is at most the squared transport duration
in mesh cells times the squared norm of the cyclic second difference,
with a universal constant. -/
theorem transport_second (u : ZMod N → ℂ) (m : ℤ) (δ : ℝ) (hδ : δ ≠ 0) :
    (∑ j, Complex.normSq (clockEvolve δ ((m : ℝ) * δ) u j - u (j - (m : ZMod N)))) ≤
      (|(m : ℝ)| * (Real.pi ^ 3 / 24)) ^ 2 * ∑ j, Complex.normSq (clockSecond u j) :=
  (transport_error u m δ hδ).trans (spectral_second_bound u m)

end Qatlib.Papers.DiscreteClock22.MainResults
