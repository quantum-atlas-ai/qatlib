/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity

@[expose] public section

/-!
# Reading out a rectangular Fourier transform from one hidden-shift copy

For the alternate `Z_M × Z_N` transform in [ChildsVanDam2007HiddenShift], §2,
the frequency in the second register remains uniform. Under a uniform prior
on the shift, any decoder of the two observed frequencies has average success
at most `M/N`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.GenHidShift05.FourierLimits.RectangularReadout

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address fibre fibre_normalized)
open Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity
  (secondFourier secondFourier_unitary fourierFibre_apply)
open Qatlib.Foundations.PureStateMath
  (QState TensorGate tensorGate_apply tensorGate_unitary ApplyGate Uniform BornProb Normalized
    normalized_applyGate normalized_uniform)
open Qatlib.Concepts.QuditTeleport.TeleportCore (norm_stdAddChar)
open Qatlib.Concepts.SpectralFilter.PhaseReadout (QFTMatrix qftMatrix_unitary)

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- The normalized block vector conditional on observing second-register Fourier frequency `z`. -/
def frequencyVector (s t z : ZMod N) : QState (Fin M) :=
  fun b => Uniform (Fin M) b * ZMod.stdAddChar ((t + (b.val : ZMod N) * s) * z)

/-- The conditional block vector has the same norm as the uniform box vector. -/
theorem frequencyVector_normalized (s t z : ZMod N) :
    Normalized (frequencyVector (M := M) s t z) := by
  unfold Normalized
  simp only [frequencyVector, norm_mul, norm_stdAddChar, mul_one]
  exact normalized_uniform (by simpa using NeZero.pos M)

/-- The positive rectangular Fourier transform applies one cyclic operation on each register. -/
def rectangularOutput (s t : ZMod N) : QState (Address M N) :=
  ApplyGate (TensorGate (QFTMatrix M) (1 : Matrix (ZMod N) (ZMod N) ℂ))
    (ApplyGate secondFourier (fibre s t))

/-- The rectangular output is a normalized state of the actual two gates. -/
theorem rectangularOutput_normalized (s t : ZMod N) :
    Normalized (rectangularOutput (M := M) s t) :=
  normalized_applyGate (tensorGate_unitary (qftMatrix_unitary (NeZero.pos M)) (one_mem _))
    (normalized_applyGate secondFourier_unitary (fibre_normalized s t))

omit [NeZero M] in
/-- A gate tensored with identity acts on each fixed slice of the second register separately. -/
private theorem apply_left_slice (U : Matrix (Fin M) (Fin M) ℂ)
    (ψ : QState (Address M N)) (b : Fin M) (z : ZMod N) :
    ApplyGate (TensorGate U (1 : Matrix (ZMod N) (ZMod N) ℂ)) ψ (b, z) =
      ApplyGate U (fun a => ψ (a, z)) b := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [tensorGate_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [NeZero M] in
/-- The rectangular Fourier amplitude is the conditional block amplitude scaled by the uniform
second-register amplitude. -/
theorem rectangularOutput_apply (s t z : ZMod N) (b : Fin M) :
    rectangularOutput s t (b, z) =
      (Real.sqrt (N : ℝ) : ℂ)⁻¹ * ApplyGate (QFTMatrix M) (frequencyVector s t z) b := by
  rw [rectangularOutput, apply_left_slice]
  simp_rw [fourierFibre_apply]
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp [frequencyVector]
  ring

/-- The second observed frequency is uniform, independently of the shift or fibre label. -/
theorem rectangular_frequency (s t z : ZMod N) :
    (∑ b : Fin M, BornProb (rectangularOutput s t) (b, z)) = (N : ℝ)⁻¹ := by
  simp only [BornProb, rectangularOutput_apply, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [show (∑ b : Fin M, ‖ApplyGate (QFTMatrix M) (frequencyVector s t z) b‖ ^ 2) = 1 from
    normalized_applyGate (qftMatrix_unitary (NeZero.pos M)) (frequencyVector_normalized s t z),
    mul_one]
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- No individual recorded pair can have greater mass than its second-frequency marginal. -/
theorem rectangular_point_le (s t : ZMod N) (p : Address M N) :
    BornProb (rectangularOutput s t) p ≤ (N : ℝ)⁻¹ := by
  obtain ⟨b, z⟩ := p
  rw [← rectangular_frequency (M := M) s t z]
  exact Finset.single_le_sum (fun c _ => sq_nonneg ‖rectangularOutput s t (c, z)‖)
    (Finset.mem_univ b)

/-- For each input shift the success weight sums the actual Born outcomes decoded to that shift. -/
def readoutSuccess (t s : ZMod N) (decode : Address M N → ZMod N) : ℝ :=
  ∑ p : Address M N, if s = decode p then BornProb (rectangularOutput s t) p else 0

/-- Each observed pair can be assigned to one shift, giving the exact dimensional upper bound
on average decoding success for a uniform prior on shifts. -/
theorem average_readout_le (t : ZMod N) (decode : Address M N → ZMod N) :
    (N : ℝ)⁻¹ * (∑ s : ZMod N, readoutSuccess t s decode) ≤ (M : ℝ) / N := by
  unfold readoutSuccess
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : (∑ p : Address M N, BornProb (rectangularOutput (decode p) t) p) ≤
      ∑ _ : Address M N, (N : ℝ)⁻¹ :=
    Finset.sum_le_sum fun p _ => rectangular_point_le (decode p) t p
  apply (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, Nat.cast_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]
  exact le_rfl

/-- For every such decoder there is a hidden shift whose one-copy success is at most `M/N`. -/
theorem exists_readout_le (t : ZMod N) (decode : Address M N → ZMod N) :
    ∃ s : ZMod N, readoutSuccess t s decode ≤ (M : ℝ) / N := by
  by_contra! hall
  have hsum :
      (∑ _ : ZMod N, (M : ℝ) / N) < (∑ s : ZMod N, readoutSuccess t s decode) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => hall s)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlt := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hN)
  have hc : (N : ℝ)⁻¹ * (∑ _ : ZMod N, (M : ℝ) / N) = (M : ℝ) / N := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hN.ne']
  rw [hc] at hlt
  exact (not_lt_of_ge (average_readout_le t decode)) hlt

/-- Mixing independent fibre labels and finite decoder seeds preserves the same average bound,
even if the decoder is allowed to depend on that label. -/
theorem mixed_average_readout_le {R : Type*} [Fintype R]
    (prob : R → ℝ) (hprob : ∀ r, 0 ≤ prob r) (hmass : ∑ r, prob r = 1)
    (fibreLabel : R → ZMod N) (decode : R → Address M N → ZMod N) :
    (∑ r, prob r * ((N : ℝ)⁻¹ * ∑ s : ZMod N, readoutSuccess (fibreLabel r) s (decode r))) ≤
      (M : ℝ) / N := by
  calc
    _ ≤ ∑ r, prob r * ((M : ℝ) / N) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (average_readout_le (fibreLabel r) (decode r)) (hprob r)
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

end Qatlib.Papers.GenHidShift05.FourierLimits.RectangularReadout
