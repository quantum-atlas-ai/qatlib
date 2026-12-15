/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockDifference
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier diagonalization of the finite clock

The two cyclic shifts in [DiscreteClock22], Eq. (42) acquire opposite
character phases in frequency coordinates. Their difference gives the sine
weight of Eq. (94). The positive-character transform decodes these coordinates,
so its inverse gives the columns of the diagonalizing basis.
-/

set_option autoImplicit false

open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N]

/-- The eigenvalue of the clock generator at cyclic Fourier mode `k`. -/
noncomputable def clockFreq (δ : ℝ) (k : ZMod N) : ℝ :=
  Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) / δ

/-- Decoding the clock register after applying the symmetric difference
multiplies each decoded component by the sine eigenvalue in Eq. (94) of
[DiscreteClock22]. The system index is unchanged. -/
theorem clock_qft {ι : Type*} (ψ : ZMod N → ι → ℂ) (i : ι) (k : ZMod N)
    {δ : ℝ} (hδ : δ ≠ 0) :
    zmodQFT (fun j => clockDiff δ ψ j i) k =
      (clockFreq δ k : ℂ) * zmodQFT (fun j => ψ j i) k := by
  let u : ZMod N → ℂ := fun j => ψ j i
  let a : ℂ := -(Complex.I / (2 * (δ : ℂ)))
  have hlin (v w : ZMod N → ℂ) :
      zmodQFT (fun j => a * (v j - w j)) k = a * (zmodQFT v k - zmodQFT w k) := by
    simp only [zmodQFT_apply]
    simp_rw [mul_left_comm (ZMod.stdAddChar _) a, mul_sub]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  change zmodQFT (fun j => a * (u (j - 1) - u (j + 1))) k = _
  rw [show (fun j : ZMod N => a * (u (j - 1) - u (j + 1))) =
      (fun j => a * (u (j + -1) - u (j + 1))) by simp only [sub_eq_add_neg], hlin,
    zmodQFT_comp_add u (-1) k, zmodQFT_comp_add u 1 k,
    mul_neg_one, neg_neg, mul_one, ← sub_mul, ← mul_assoc]
  let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (N : ℝ)
  have hchar : ZMod.stdAddChar k = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hneg : ZMod.stdAddChar (-k) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← conj_stdAddChar, hchar, Complex.exp_ofReal_mul_I]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg]
  rw [hneg, hchar, Complex.exp_ofReal_mul_I]
  have hdiff : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I -
      ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin θ : ℂ) := by ring
  rw [hdiff]
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  have hscalar : a * (2 * Complex.I * (Real.sin θ : ℂ)) = (clockFreq δ k : ℂ) := by
    dsimp [a, clockFreq]
    change -(Complex.I / (2 * (δ : ℂ))) * (2 * Complex.I * (Real.sin θ : ℂ)) =
      ((Real.sin θ / δ : ℝ) : ℂ)
    rw [Complex.ofReal_div]
    field_simp
    linear_combination -(Real.sin θ : ℂ) * Complex.I_mul_I
  rw [hscalar]

/-- Eq. (94) acts by a Fourier change of basis, the diagonal sine weight,
and the inverse change of basis, on every system coordinate. -/
theorem clock_qft_recon {ι : Type*} (ψ : ZMod N → ι → ℂ) (i : ι)
    {δ : ℝ} (hδ : δ ≠ 0) :
    (fun j => clockDiff δ ψ j i) = zmodQFTInv
      (fun k => (clockFreq δ k : ℂ) * zmodQFT (fun j => ψ j i) k) := by
  have h := funext (fun k => clock_qft ψ i k hδ)
  simpa only [zmodQFTInv_zmodQFT] using congrArg zmodQFTInv h

end Qatlib.Papers.DiscreteClock22.MainResults
