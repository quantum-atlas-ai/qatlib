/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Mathlib.Data.Nat.Totient

@[expose] public section

/-!
# Single-copy Fourier readout for the generalized hidden shift

Pad the block address by zero into the cyclic group, then apply the locked
positive cyclic Fourier gate on both registers. This gives the amplitude and
the exact-relation Born probability in [ChildsVanDam2007HiddenShift], §2.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.GenHidShift05.FourierLimits.SingleCopyFourier

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address fibre fibre_normalized offset_eq_iff)
open Qatlib.Foundations.PureStateMath
  (QState Ket Uniform TensorGate tensorGate_apply tensorGate_unitary ApplyGate BornProb MeasureProb
    Normalized normalized_applyGate)
open Qatlib.Concepts.QuditTeleport.TeleportCore
  (zmodQFTGate zmodQFTGate_apply zmodQFTGate_unitary sum_stdAddChar_mul norm_stdAddChar)

variable {M N : ℕ} [NeZero N]

/-- The first address is inserted as its ordinary natural representative in the cyclic group. -/
def blockEmbedding (h : M ≤ N) : Fin M ↪ ZMod N where
  toFun b := (b.val : ZMod N)
  inj' := by
    intro b c eq
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt (lt_of_lt_of_le b.isLt h)).symm.trans
      ((congrArg ZMod.val eq).trans (ZMod.val_natCast_of_lt (lt_of_lt_of_le c.isLt h)))

/-- Extend the fibre ket by zero from `Fin M × ZMod N` to `ZMod N × ZMod N`. -/
def paddedFibre (h : M ≤ N) (s t : ZMod N) : QState (ZMod N × ZMod N) :=
  ∑ b : Fin M, ((Real.sqrt (M : ℝ) : ℂ)⁻¹) •
    Ket (blockEmbedding h b, t + (b.val : ZMod N) * s)

omit [NeZero N] in
/-- On the embedded part of the register the zero extension recovers the original fibre ket. -/
theorem paddedFibre_on_block (h : M ≤ N) (s t : ZMod N) (b : Fin M) (a : ZMod N) :
    paddedFibre h s t (blockEmbedding h b, a) = fibre s t (b, a) := by
  simp only [paddedFibre, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp only [Ket, Prod.mk.injEq, true_and, fibre, offset_eq_iff, Uniform, Fintype.card_fin]
    split_ifs <;> simp
  · intro c _ hc
    have hbc : blockEmbedding h b ≠ blockEmbedding h c :=
      fun he => hc ((blockEmbedding h).injective he).symm
    simp [Ket, hbc]
  · simp

omit [NeZero N] in
/-- Outside the image of the ordinary block labels the extended amplitude is zero. -/
theorem paddedFibre_off_block (h : M ≤ N) (s t r a : ZMod N)
    (outside : ∀ b : Fin M, r ≠ blockEmbedding h b) :
    paddedFibre h s t (r, a) = 0 := by
  simp only [paddedFibre, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro b _
  simp [Ket, outside b]

/-- The canonical register embedding used for zero-padding the label coordinate. -/
def addressEmbedding (h : M ≤ N) : Address M N ↪ (ZMod N × ZMod N) where
  toFun p := (blockEmbedding h p.1, p.2)
  inj' := by
    intro p q he
    exact Prod.ext ((blockEmbedding h).injective
      (congrArg (fun a : ZMod N × ZMod N => a.1) he))
      (congrArg (fun a : ZMod N × ZMod N => a.2) he)

/-- Padding the conditioned fibre preserves its norm. -/
theorem paddedFibre_normalized [NeZero M] (h : M ≤ N) (s t : ZMod N) :
    Normalized (paddedFibre h s t) := by
  unfold Normalized
  have he : (∑ p ∈ Finset.univ.map (addressEmbedding h), ‖paddedFibre h s t p‖ ^ 2) =
      ∑ p : ZMod N × ZMod N, ‖paddedFibre h s t p‖ ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hout
    have houtside : ∀ b : Fin M, p.1 ≠ blockEmbedding h b := by
      intro b hb
      apply hout
      exact Finset.mem_map.mpr ⟨(b, p.2), Finset.mem_univ _,
        Prod.ext hb.symm rfl⟩
    have hzero := paddedFibre_off_block h s t p.1 p.2 houtside
    rw [show paddedFibre h s t p = 0 from hzero]
    simp
  rw [← he, Finset.sum_map]
  simp only [addressEmbedding, Function.Embedding.coeFn_mk, paddedFibre_on_block]
  exact fibre_normalized (M := M) s t

/-- The positive cyclic Fourier gate on each of the two padded registers. -/
def fullFourier : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
  TensorGate zmodQFTGate zmodQFTGate

/-- The two-register operation in Eq. (4) is a unitary. -/
theorem fullFourier_unitary : fullFourier (N := N) ∈ Matrix.unitaryGroup (ZMod N × ZMod N) ℂ :=
  tensorGate_unitary (zmodQFTGate_unitary (NeZero.pos N)) (zmodQFTGate_unitary (NeZero.pos N))

/-- The actual state after the transform of the conditioned, zero-padded fibre. -/
def output (h : M ≤ N) (s t : ZMod N) : QState (ZMod N × ZMod N) :=
  ApplyGate fullFourier (paddedFibre h s t)

/-- The two-register transformed output is a normalized quantum state. -/
theorem output_normalized [NeZero M] (h : M ≤ N) (s t : ZMod N) :
    Normalized (output h s t) :=
  normalized_applyGate fullFourier_unitary (paddedFibre_normalized h s t)

/-- A double inverse square root gives the inverse cardinality. -/
private theorem inv_sqrt_mul_inv_sqrt (n : ℕ) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * (Real.sqrt (n : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
  have h : (Real.sqrt n : ℝ)⁻¹ * (Real.sqrt n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, h]
  push_cast
  rfl

/-- Eq. (4), with the exact positive character, address sum and scalar normalization. -/
theorem output_apply (h : M ≤ N) (s t y z : ZMod N) :
    output h s t (y, z) =
      (N : ℂ)⁻¹ * (Real.sqrt (M : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (t * z) *
        (∑ b : Fin M, ZMod.stdAddChar ((b.val : ZMod N) * (y + s * z))) := by
  let a : ℂ := (Real.sqrt (M : ℝ) : ℂ)⁻¹
  let point : Fin M → ZMod N × ZMod N :=
    fun b => (blockEmbedding h b, t + (b.val : ZMod N) * s)
  have hgate : output h s t (y, z) = ∑ b : Fin M, a * fullFourier (y, z) (point b) := by
    change (fullFourier.mulVec (∑ b : Fin M, a • Ket (point b))) (y, z) = _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (point b)]
    · simp [Ket, mul_comm]
    · intro j _ hj
      simp [Ket, hj]
    · simp
  rw [hgate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [show fullFourier (y, z) (point b) =
      zmodQFTGate y (b.val : ZMod N) * zmodQFTGate z (t + (b.val : ZMod N) * s) from rfl,
    zmodQFTGate_apply, zmodQFTGate_apply]
  have hphase : y * (b.val : ZMod N) + z * (t + (b.val : ZMod N) * s) =
      t * z + (b.val : ZMod N) * (y + s * z) := by ring
  calc
    _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) * a *
        (ZMod.stdAddChar (y * (b.val : ZMod N)) *
          ZMod.stdAddChar (z * (t + (b.val : ZMod N) * s))) := by ring
    _ = _ := by
      rw [inv_sqrt_mul_inv_sqrt, ← AddChar.map_add_eq_mul, hphase, AddChar.map_add_eq_mul]
      ring

/-- Each exact-relation point in Eq. (4) has Born mass `M / N²`. -/
theorem born_on_relation [NeZero M] (h : M ≤ N) (s t z : ZMod N) :
    BornProb (output h s t) (-(s * z), z) = (M : ℝ) / (N : ℝ)^2 := by
  rw [BornProb, output_apply]
  simp only [neg_add_cancel, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [norm_mul, norm_mul, norm_stdAddChar, mul_one, norm_mul, norm_inv, norm_inv,
    Complex.norm_natCast, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrt : Real.sqrt (M : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hM
  field_simp [hsqrt, hN.ne']
  rw [Real.sq_sqrt hM.le]

/-- The observed modular relation is represented by this injectively indexed graph. -/
def relationEmbedding (s : ZMod N) : ZMod N ↪ ZMod N × ZMod N where
  toFun z := (-(s * z), z)
  inj' := by
    intro z w eq
    exact congrArg Prod.snd eq

/-- Summing the actual Born weights over the graph gives `M / N` exactly. -/
theorem measure_relation [NeZero M] (h : M ≤ N) (s t : ZMod N) :
    MeasureProb (output h s t) (Finset.univ.map (relationEmbedding s)) = (M : ℝ) / N := by
  rw [MeasureProb, Finset.sum_map]
  simp only [relationEmbedding, Function.Embedding.coeFn_mk, born_on_relation h s t,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]

/-- A power-width domain has an exponential-in-log upper bound on this particular relation
event. The exponent is a positive rate when the width exponent is strictly below one. -/
theorem measure_relation_power_width [NeZero M] (h : M ≤ N) (s t : ZMod N)
    (ε : ℝ) (hM : (M : ℝ) ≤ (N : ℝ) ^ ε) :
    MeasureProb (output h s t) (Finset.univ.map (relationEmbedding s)) ≤
      Real.exp (-(1 - ε) * Real.log (N : ℝ)) := by
  rw [measure_relation]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  calc
    _ ≤ (N : ℝ) ^ ε / N := div_le_div_of_nonneg_right hM hN.le
    _ = Real.exp (Real.log (N : ℝ) * ε) / Real.exp (Real.log (N : ℝ)) := by
      rw [Real.rpow_def_of_pos hN, Real.exp_log hN]
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      ring

/-- At full width the natural address embedding ranges over the entire cyclic group. -/
theorem blockEmbedding_surjective :
    Function.Surjective (blockEmbedding (le_rfl : N ≤ N)) := by
  intro z
  exact ⟨⟨z.val, z.val_lt⟩, ZMod.natCast_zmod_val z⟩

/-- In the square case the address character sum is the full cyclic orthogonality sum. -/
private theorem square_character_sum (u : ZMod N) :
    (∑ b : Fin N, ZMod.stdAddChar ((b.val : ZMod N) * u)) =
      if u = 0 then (N : ℂ) else 0 := by
  let e := Equiv.ofBijective (blockEmbedding (le_rfl : N ≤ N))
    ⟨(blockEmbedding (le_rfl : N ≤ N)).injective, blockEmbedding_surjective⟩
  calc
    _ = ∑ a : ZMod N, ZMod.stdAddChar (a * u) :=
      e.sum_comp (fun a => ZMod.stdAddChar (a * u))
    _ = _ := by simpa only [mul_comm u] using sum_stdAddChar_mul u

/-- Eq. (5), the exact Fourier amplitudes when the block domain is the full cyclic group. -/
theorem output_square (s t y z : ZMod N) :
    output (le_rfl : N ≤ N) s t (y, z) =
      if y = -(s * z) then (Real.sqrt (N : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (t * z) else 0 := by
  rw [output_apply, square_character_sum]
  by_cases h : y = -(s * z)
  · have hzero : y + s * z = 0 := add_eq_zero_iff_eq_neg.mpr h
    simp only [ite_eq_left hzero, ite_eq_left h]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    calc
      _ = ((N : ℂ)⁻¹ * N) *
          ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (t * z)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hN, one_mul]
  · have hnonzero : y + s * z ≠ 0 := fun he => h (add_eq_zero_iff_eq_neg.mp he)
    simp only [ite_eq_right hnonzero, ite_eq_right h, mul_zero]

/-- Eq. (5) gives uniform frequency on the relation and zero mass off it. -/
theorem born_square (s t y z : ZMod N) :
    BornProb (output (le_rfl : N ≤ N) s t) (y, z) =
      if y = -(s * z) then (N : ℝ)⁻¹ else 0 := by
  by_cases h : y = -(s * z)
  · rw [ite_eq_left h, h, born_on_relation]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
  · rw [ite_eq_right h, BornProb, output_square, ite_eq_right h]
    simp

/-- The relation event with an invertible frequency is indexed by the unit group. -/
def unitRelationEmbedding (s : ZMod N) : (ZMod N)ˣ ↪ ZMod N × ZMod N where
  toFun u := relationEmbedding s u.val
  inj' := by
    intro u v he
    exact Units.ext ((relationEmbedding s).injective he)

/-- On the square domain the Born probability of an invertible graph outcome is `φ(N)/N`. -/
theorem measure_unit_relation (s t : ZMod N) :
    MeasureProb (output (le_rfl : N ≤ N) s t) (Finset.univ.map (unitRelationEmbedding s)) =
      (Nat.totient N : ℝ) / N := by
  rw [MeasureProb, Finset.sum_map]
  simp only [unitRelationEmbedding, relationEmbedding, Function.Embedding.coeFn_mk,
    born_square, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ZMod.card_units_eq_totient, div_eq_mul_inv]

/-- Recover the hidden shift from a readout with an invertible frequency. -/
def decodeUnit (y : ZMod N) (z : (ZMod N)ˣ) : ZMod N := -y * (z⁻¹ : (ZMod N)ˣ).val

omit [NeZero N] in
/-- A graph outcome with unit frequency is decoded exactly, also for composite moduli. -/
theorem decode_unit_relation (s : ZMod N) (z : (ZMod N)ˣ) :
    decodeUnit (-(s * z.val)) z = s := by
  simp [decodeUnit, mul_assoc]

end Qatlib.Papers.GenHidShift05.FourierLimits.SingleCopyFourier
