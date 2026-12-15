/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.ObliviousAmplitudeAmplification
public import Qatlib.Papers.SlowHamSim26.Amplification.Definitions
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full-output stability of Floquet oblivious amplification

Theorem 5.3 and Appendix A.3 of Zhao, Li, and An bound the error in the
entire amplified output by four times the half-amplitude block error.
The estimate below assumes the half-amplitude approximation as input.

<https://arxiv.org/html/2608.17653v1#S5.Thmtheorem3>
-/

namespace Qatlib.Papers.SlowHamSim26.Amplification

open Matrix
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.CoherentSim.ResetDiscard (ObliviousAmplitudeAmplification)
open Qatlib.Papers.SlowHamSim26.Amplification (ancillaOp Rmat Uamp1 Uamp2)
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

/-- The full-output amplification error is at most twice the error of the doubled block.
The target is isometric on the prepared projection, including its normalization. -/
theorem oblivious_amplification_doubled_block_error {R : Type*}
    [NormedRing R] [StarRing R] [CStarRing R] (P W B : R)
    (hP : IsStarProjection P) (hW : W ∈ unitary R)
    (hPB : P * B = B) (hB : star B * B = P) :
    ‖ObliviousAmplitudeAmplification P W * P - B‖ ≤ 2 * ‖2 * (P * W * P) - B‖ := by
  let F : R := 1 - 2 * P
  let Q : R := W * F * star W
  let D : R := 2 * (P * W * P) - B
  have hF : F ∈ unitary R := by
    dsimp only [F]
    rw [show 1 - 2 * P = 2 * (1 - P) - 1 by noncomm_ring]
    exact hP.one_sub.two_mul_sub_one_mem_unitary
  have hQ : Q ∈ unitary R := mul_mem (mul_mem hW hF) (Unitary.star_mem hW)
  have hFP : F * P = -P := by
    calc
      _ = P - 2 * (P * P) := by dsimp only [F]; noncomm_ring
      _ = _ := by rw [hP.isIdempotentElem.eq]; noncomm_ring
  have hQWP : Q * (W * P) = -(W * P) := by
    calc
      _ = W * F * (star W * W) * P := by dsimp only [Q]; noncomm_ring
      _ = _ := by
        rw [Unitary.star_mul_self_of_mem hW, mul_one, mul_assoc, hFP, mul_neg]
  have hOut : ObliviousAmplitudeAmplification P W * P =
      W * P + 2 * (Q * (P * W * P)) := by
    rw [show ObliviousAmplitudeAmplification P W = -(Q * F * W) by rfl]
    calc
      _ = -(Q * (W * P)) + 2 * (Q * (P * W * P)) := by dsimp only [F]; noncomm_ring
      _ = _ := by rw [hQWP, neg_neg]
  have hstarD : star D * B = 2 * (P * star W * B) - P := by
    have hD : star D = 2 * (P * star W * P) - star B := by
      simp only [D, two_mul, star_sub, star_add, star_mul, hP.isSelfAdjoint.star_eq, mul_assoc]
    rw [hD]
    calc
      _ = 2 * (P * star W * (P * B)) - star B * B := by noncomm_ring
      _ = _ := by rw [hPB, hB]
  have hQB : Q * B = B - 2 * (W * P * star W * B) := by
    calc
      _ = W * star W * B - 2 * (W * P * star W * B) := by dsimp only [Q, F]; noncomm_ring
      _ = _ := by rw [Unitary.mul_star_self_of_mem hW, one_mul]
  have herror : ObliviousAmplitudeAmplification P W * P - B =
      Q * D - W * (star D * B) := by
    rw [hOut]
    calc
      _ = 2 * (Q * (P * W * P)) - (B - 2 * (W * P * star W * B)) -
          W * (2 * (P * star W * B) - P) := by noncomm_ring
      _ = _ := by
        rw [← hQB, ← hstarD]
        dsimp only [D]
        noncomm_ring
  have hBn : ‖B‖ ≤ 1 := by
    have hsq : ‖B‖ * ‖B‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hB]
      exact IsStarProjection.norm_le P hP
    by_contra! h
    nlinarith [mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)]
  calc
    _ = ‖Q * D - W * (star D * B)‖ := by rw [herror]
    _ ≤ ‖Q * D‖ + ‖W * (star D * B)‖ := norm_sub_le _ _
    _ = ‖D‖ + ‖star D * B‖ := by
      rw [CStarRing.norm_mem_unitary_mul D hQ, CStarRing.norm_mem_unitary_mul _ hW]
    _ ≤ ‖D‖ + ‖D‖ := by
      apply add_le_add_right
      exact (norm_mul_le _ _).trans (by rw [norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) hBn)
    _ = _ := by rw [two_mul]

/-- The source's diagonal reflection acts as twice the zero fiber projector minus identity. -/
private theorem ancilla_reflection_eq {L d : ℕ} (j : Fin (2 * L)) :
    ancillaOp (d := d) (Rmat j) = 2 * FiberProjector (I := Fin d) j - 1 := by
  rw [two_mul (FiberProjector (I := Fin d) j)]
  ext ⟨a, i⟩ ⟨b, i'⟩
  rw [Matrix.sub_apply, Matrix.add_apply, fiberProjector_apply, Matrix.one_apply]
  by_cases hab : a = b <;> by_cases hij : i = i' <;> by_cases hbj : b = j <;>
    by_cases haj : a = j <;> simp [ancillaOp, Rmat, Prod.mk.injEq, hab, hij, hbj, haj]

/-- For the actual Floquet amplification word, the full-output error on the zero
fiber is at most four times the half-amplitude operator-norm error. -/
theorem floquet_amplification_error {L d : ℕ} (T t : ℝ)
    (Hm : ℤ → Matrix (Fin d) (Fin d) ℂ)
    (Uini : Matrix (Fin (2 * L)) (Fin (2 * L)) ℂ) (j : Fin (2 * L))
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : Uamp1 T Hm Uini t ∈ Matrix.unitaryGroup (Fin (2 * L) × Fin d) ℂ) :
    ‖Uamp2 T Hm Uini j t * FiberProjector j - FiberEmbed j U‖ ≤
      4 * ‖FiberProjector j * Uamp1 T Hm Uini t * FiberProjector j -
        (1 / 2 : ℂ) • FiberEmbed j U‖ := by
  let P := FiberProjector (I := Fin d) j
  let W := Uamp1 T Hm Uini t
  let B := FiberEmbed j U
  have hWord : Uamp2 T Hm Uini j t = ObliviousAmplitudeAmplification P W := by
    unfold Uamp2 ObliviousAmplitudeAmplification
    rw [ancilla_reflection_eq]
    change -(W * (2 * P - 1) * star W * (2 * P - 1) * W) =
      -(W * (1 - 2 * P) * star W * (1 - 2 * P) * W)
    noncomm_ring
  have hPB : P * B = B := by
    dsimp only [P, B]
    rw [fiberProjector_eq_fiberEmbed_one, fiberEmbed_mul, one_mul]
  have hB : star B * B = P := by
    have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    dsimp only [P, B]
    rw [Matrix.star_eq_conjTranspose, fiberEmbed_conjTranspose, fiberEmbed_mul,
      hUU, fiberProjector_eq_fiberEmbed_one]
  have H := oblivious_amplification_doubled_block_error P W B
    (isOrthogonalProjector_fiberProjector j) hW hPB hB
  have hscale : 2 * (P * W * P) - B =
      (2 : ℂ) • (P * W * P - (1 / 2 : ℂ) • B) := by
    rw [smul_sub, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul]
    rw [two_mul (P * W * P), two_smul ℂ (P * W * P)]
  rw [hscale, norm_smul, Complex.norm_two] at H
  rw [hWord]
  exact H.trans_eq (by ring)

end Qatlib.Papers.SlowHamSim26.Amplification
