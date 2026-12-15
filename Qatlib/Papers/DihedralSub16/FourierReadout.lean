/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle

/-!
# Fourier interference for a shifted difference set

[DihedralSub16], Algorithm 1, pages 7–8. The cyclic membership word is
followed by Fourier analysis and multiplication by the conjugate phases
of the unshifted character sums. The inverse transform recovers the
distinguished shift amplitude and the uniform residual. The inverse
transform and shift conventions return the literal translation parameter.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.DihedralSub16.FourierReadout

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryWordCore.QueryMachinery

variable {N : ℕ} [NeZero N]

/-- The source character sum of the reference set at a frequency. -/
def setSum (D : Finset (ZMod N)) (k : ZMod N) : ℂ := ∑ x ∈ D, ZMod.stdAddChar (k * x)

/-- The normalized reference phase correction. The trivial frequency passes through unchanged. -/
def correction (D : Finset (ZMod N)) (a : ℝ) (k : ZMod N) : ℂ :=
  if k = 0 then 1 else star (setSum D k) / (a : ℂ)

/-- Flat nontrivial gains make the reference correction a diagonal unitary. -/
theorem correction_unitary (D : Finset (ZMod N)) (a : ℝ)
    (ha : 0 < a) (hflat : ∀ k, k ≠ 0 → ‖setSum D k‖ = a) :
    diagonal (correction D a) ∈ Matrix.unitaryGroup (ZMod N) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro k
  by_cases hk : k = 0
  · simp [correction, hk]
  · simp [correction, hk, hflat k hk, abs_of_pos ha, ha.ne']

/-- The first two physical gates of the algorithm on a uniform input. -/
def queriedSpectrum (D : Finset (ZMod N)) (s : ZMod N) : QState (ZMod N) :=
  ApplyGate zmodQFTGate
    (ApplyGate (PhaseOracle fun x => decide (x - s ∈ D)) (Uniform (ZMod N)))

/-- Fourier analysis at a shifted input separates the character sum, trivial mode, and
the known shift-dependent phase. -/
theorem membership_spectrum (D : Finset (ZMod N)) (s k : ZMod N) :
    queriedSpectrum D s k = ZMod.stdAddChar (k * s) *
      ((if k = 0 then 1 else 0) - (2 : ℂ) / N * setSum D k) := by
  let b : ℂ := (Real.sqrt (N : ℝ) : ℂ)⁻¹
  let reference : ZMod N → ℂ := fun x => (if x ∈ D then (-1 : ℂ) else 1) * b
  have hb : b * b = (N : ℂ)⁻¹ := by
    dsimp [b]
    rw [← pow_two, inv_pow]
    congr 1
    have hN : (0 : ℝ) ≤ N := by positivity
    exact_mod_cast Real.sq_sqrt hN
  have hψ : ApplyGate (PhaseOracle (fun x => decide (x - s ∈ D))) (Uniform (ZMod N)) =
      (fun x => reference (x + -s)) := by
    funext x
    rw [applyGate_phaseOracle]
    simp [Uniform, ZMod.card, sub_eq_add_neg, b, reference]
  rw [queriedSpectrum, hψ, applyGate_zmodQFTGate, zmodQFT_comp_add reference (-s) k]
  simp only [mul_neg, neg_neg]
  congr 1
  rw [zmodQFT_apply]
  change b * ∑ x, ZMod.stdAddChar (x * k) * ((if x ∈ D then (-1 : ℂ) else 1) * b) = _
  have hterm (x : ZMod N) :
      ZMod.stdAddChar (x * k) * ((if x ∈ D then (-1 : ℂ) else 1) * b) =
        b * (ZMod.stdAddChar (k * x) - if x ∈ D then 2 * ZMod.stdAddChar (k * x) else 0) := by
    by_cases hx : x ∈ D <;> simp [hx, mul_comm x k] <;> ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, hb, Finset.sum_sub_distrib, sum_stdAddChar_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  unfold setSum
  by_cases hk : k = 0
  · simp only [hk, ite_true]
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
  · simp [hk]
    ring

/-- After phase correction, every nontrivial mode has the same negative real gain and
retains only the shift phase. -/
theorem flat_corrected_amplitude (D : Finset (ZMod N)) (s k : ZMod N) (a : ℝ)
    (ha : 0 < a) (hk : k ≠ 0) (hflat : ‖setSum D k‖ = a) :
    ApplyGate (diagonal (correction D a)) (queriedSpectrum D s) k =
      -((2 : ℂ) * (a : ℂ) / N) * ZMod.stdAddChar (k * s) := by
  rw [applyGate_diagonal]
  change correction D a k * queriedSpectrum D s k = _
  rw [membership_spectrum, correction, ite_eq_right hk, ite_eq_right hk]
  have hn : star (setSum D k) * setSum D k = (a : ℂ) ^ 2 := by
    rw [show star (setSum D k) = (starRingEnd ℂ) (setSum D k) from rfl,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hflat, Complex.ofReal_pow]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : (star (setSum D k) / (a : ℂ)) * setSum D k = (a : ℂ) := by
    rw [div_mul_eq_mul_div, hn, pow_two, mul_div_cancel_right₀ _ ha']
  calc
    _ = -((2 : ℂ) / N) * ((star (setSum D k) / (a : ℂ)) * setSum D k)
        * ZMod.stdAddChar (k * s) := by ring
    _ = _ := by rw [hc]; ring

/-- The exact final circuit state before basis measurement. -/
def differenceOutput (D : Finset (ZMod N)) (s : ZMod N) (a : ℝ) : QState (ZMod N) :=
  ApplyGate (zmodQFTGate (N := N))ᴴ
    (ApplyGate (diagonal (correction D a)) (queriedSpectrum D s))

/-- The actual final state contains one shifted basis component plus a uniform residual.
The diagonal correction is conjugated, so the forward Fourier phase is cancelled. -/
theorem difference_readout_state (D : Finset (ZMod N)) (s : ZMod N) (a : ℝ)
    (ha : 0 < a) (hflat : ∀ k, k ≠ 0 → ‖setSum D k‖ = a) :
    differenceOutput D s a =
      (-2 * (a : ℂ) / (Real.sqrt (N : ℝ) : ℂ)) • (Ket s) +
        (1 - (2 : ℂ) * D.card / N + (2 : ℂ) * (a : ℂ) / N) • Uniform (ZMod N) := by
  let A : ℂ := -2 * (a : ℂ) / (Real.sqrt (N : ℝ) : ℂ)
  let B : ℂ := 1 - (2 : ℂ) * D.card / N + (2 : ℂ) * (a : ℂ) / N
  have hroot : (Real.sqrt (N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hsqrt : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (show (0 : ℝ) < N by exact_mod_cast NeZero.pos N)).ne'
  have hscale : A * (Real.sqrt (N : ℝ) : ℂ)⁻¹ = -((2 : ℂ) * (a : ℂ) / N) := by
    dsimp [A]
    rw [← hroot]
    field_simp
  have hpre : ApplyGate (diagonal (correction D a)) (queriedSpectrum D s) =
      A • ApplyGate zmodQFTGate (Ket s) + B • Ket 0 := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, applyGate_eq_mulVec_ket,
      zmodQFTGate_apply]
    rw [← mul_assoc, hscale]
    by_cases hk : k = 0
    · subst k
      simp [applyGate_diagonal, membership_spectrum, correction, setSum,
        Qatlib.Foundations.PureStateMath.Ket, B]
      ring
    · rw [flat_corrected_amplitude D s k a ha hk (hflat k hk)]
      simp [Qatlib.Foundations.PureStateMath.Ket, hk]
  have hInv : (zmodQFTGate (N := N))ᴴ * zmodQFTGate = 1 := by
    have hh := Matrix.mem_unitaryGroup_iff'.mp (zmodQFTGate_unitary (NeZero.pos N))
    simpa only [Matrix.star_eq_conjTranspose] using hh
  have hzero : ApplyGate (zmodQFTGate (N := N))ᴴ (Ket 0) = Uniform (ZMod N) := by
    funext k
    simp [applyGate_eq_mulVec_ket, Matrix.conjTranspose_apply, zmodQFTGate_apply, Uniform,
      ZMod.card, star_inv₀]
  rw [differenceOutput, hpre]
  change (zmodQFTGate (N := N))ᴴ *ᵥ (A • (zmodQFTGate *ᵥ Ket s) + B • Ket 0) = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hInv,
    Matrix.one_mulVec]
  exact congrArg (fun u => A • Ket s + B • u) hzero

end Qatlib.Papers.DihedralSub16.FourierReadout
