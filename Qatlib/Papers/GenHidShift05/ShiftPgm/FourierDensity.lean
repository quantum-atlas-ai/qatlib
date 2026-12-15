/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Qatlib.Concepts.Information.Instruments.InstrumentCore.PovmBridge.MeasurementNetwork
public import Qatlib.Papers.GenHidShift05.MainResults.MatrixSumMoments

@[expose] public section

/-!
# Fourier blocks of the generalized hidden-shift density matrix

The positive cyclic Fourier gate on the second register preserves the block
address and leaves the mixed state diagonal in its frequency labels. This
gives the Fourier-transformed entries in [ChildsVanDam2007HiddenShift], Eq. (6).
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix

namespace Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity

open OraclePreparation (Address fibre offset_eq_iff shiftDensity oracleDensity
  source_preparation queriedCopies forget_copies)
open Qatlib.Foundations.PureStateMath (QState ApplyGate Uniform TensorGate tensorGate_apply
  tensorGate_unitary)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.QuditTeleport.TeleportCore
  (zmodQFTGate zmodQFTGate_apply zmodQFTGate_unitary conj_stdAddChar sum_stdAddChar_mul)
open Qatlib.Concepts.InstrumentCore.PovmBridge (conjugate_outerProduct)
open Qatlib.Papers.GenHidShift05.MainResults (boxDot)

variable {M N : ℕ} [NeZero N]

/-- Apply the positive cyclic Fourier gate only to the cyclic coordinate. -/
def secondFourier : Matrix (Address M N) (Address M N) ℂ :=
  TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) zmodQFTGate

/-- The operation on the cyclic coordinate, tensored with identity, is unitary. -/
theorem secondFourier_unitary :
    secondFourier (M := M) (N := N) ∈ Matrix.unitaryGroup (Address M N) ℂ :=
  tensorGate_unitary (one_mem _) (zmodQFTGate_unitary (NeZero.pos N))

/-- The actual Fourier amplitude of a conditional fibre at block address and frequency `p`. -/
theorem fourierFibre_apply (s z : ZMod N) (p : Address M N) :
    ApplyGate secondFourier (fibre s z) p =
      (Real.sqrt (N : ℝ) : ℂ)⁻¹ * Uniform (Fin M) p.1 *
        ZMod.stdAddChar ((z + (p.1.val : ZMod N) * s) * p.2) := by
  obtain ⟨b, x⟩ := p
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type_right]
  simp only [secondFourier, tensorGate_apply, Matrix.one_apply, mul_assoc, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hf (y : ZMod N) : fibre (M := M) s z (b, y) =
      if y = z + (b.val : ZMod N) * s then Uniform (Fin M) b else 0 := by
    unfold fibre
    simp only [offset_eq_iff]
  simp only [hf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    zmodQFTGate_apply]
  rw [mul_comm x]
  ring

/-- The Fourier density operator is the actual unitary conjugation of the prepared mixture. -/
def fourierDensity (s : ZMod N) : Matrix (Address M N) (Address M N) ℂ :=
  secondFourier * shiftDensity s * secondFourierᴴ

/-- Linearity transports the normalized fibre ensemble through the common Fourier gate. -/
theorem fourierDensity_mixture (s : ZMod N) :
    fourierDensity (M := M) s = (N : ℂ)⁻¹ •
      ∑ z : ZMod N, outerProduct (ApplyGate secondFourier (fibre s z)) := by
  simp only [fourierDensity, shiftDensity, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, conjugate_outerProduct]
  rfl

/-- An inverse-square-root amplitude times its complex conjugate. -/
private theorem inv_sqrt_conj (n : ℕ) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) ((Real.sqrt (n : ℝ) : ℂ)⁻¹) =
      (n : ℂ)⁻¹ := by
  have h : (Real.sqrt n : ℝ)⁻¹ * (Real.sqrt n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, h]
  push_cast
  rfl

/-- The outer product of a Fourier fibre has the relative phase of its two addresses. -/
private theorem fourier_outer_apply (s z : ZMod N) (p q : Address M N) :
    outerProduct (ApplyGate secondFourier (fibre s z)) p q =
      ((M : ℂ) * N)⁻¹ *
        ZMod.stdAddChar (s * ((p.1.val : ZMod N) * p.2 - (q.1.val : ZMod N) * q.2)) *
        ZMod.stdAddChar ((p.2 - q.2) * z) := by
  rw [outerProduct_apply, fourierFibre_apply, fourierFibre_apply]
  simp only [Uniform, Fintype.card_fin, map_mul, conj_stdAddChar]
  let a : ℂ := (Real.sqrt (N : ℝ) : ℂ)⁻¹
  let b : ℂ := (Real.sqrt (M : ℝ) : ℂ)⁻¹
  let u : ZMod N := (z + (p.1.val : ZMod N) * s) * p.2
  let v : ZMod N := (z + (q.1.val : ZMod N) * s) * q.2
  change (a * b * ZMod.stdAddChar u) *
      ((starRingEnd ℂ) a * (starRingEnd ℂ) b * ZMod.stdAddChar (-v)) = _
  have hu : u + -v =
      s * ((p.1.val : ZMod N) * p.2 - (q.1.val : ZMod N) * q.2) + (p.2 - q.2) * z := by
    dsimp [u, v]
    ring
  calc
    _ = (b * (starRingEnd ℂ) b) * (a * (starRingEnd ℂ) a) *
          (ZMod.stdAddChar u * ZMod.stdAddChar (-v)) := by ring
    _ = _ := by
      rw [show b * (starRingEnd ℂ) b = (M : ℂ)⁻¹ from inv_sqrt_conj M,
        show a * (starRingEnd ℂ) a = (N : ℂ)⁻¹ from inv_sqrt_conj N,
        ← mul_inv_rev, mul_comm (N : ℂ) (M : ℂ),
        ← AddChar.map_add_eq_mul, hu, AddChar.map_add_eq_mul, mul_assoc]

/-- Averaging the independent fibre label removes cross-frequency entries while retaining the
shift-dependent phase in each frequency block. -/
theorem fourierDensity_apply (s : ZMod N) (p q : Address M N) :
    fourierDensity s p q = if p.2 = q.2 then
      ((M : ℂ) * N)⁻¹ * ZMod.stdAddChar (s *
        ((p.1.val : ZMod N) * p.2 - (q.1.val : ZMod N) * q.2)) else 0 := by
  simp only [fourierDensity_mixture, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    fourier_outer_apply, ← Finset.mul_sum, sum_stdAddChar_mul, sub_eq_zero]
  by_cases h : p.2 = q.2
  · simp only [ite_eq_left h]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    calc
      _ = ((N : ℂ)⁻¹ * N) * (((M : ℂ) * N)⁻¹ *
          ZMod.stdAddChar (s * ((p.1.val : ZMod N) * p.2 - (q.1.val : ZMod N) * q.2))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hN, one_mul]
  · simp only [ite_eq_right h, mul_zero]

/-- The tensor power of a matrix, indexed by functions recording the addresses of all copies. -/
def copyMatrix {I : Type*} (k : ℕ) (U : Matrix I I ℂ) : Matrix (Fin k → I) (Fin k → I) ℂ :=
  Matrix.of fun p q => ∏ i : Fin k, U (p i) (q i)

/-- The finite product-of-sums law makes the tensor power respect matrix multiplication. -/
theorem copyMatrix_mul {I : Type*} [Fintype I] (k : ℕ) (U V : Matrix I I ℂ) :
    copyMatrix k U * copyMatrix k V = copyMatrix k (U * V) := by
  ext p q
  simp only [Matrix.mul_apply, copyMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin k => I)
    (fun i a => U (p i) a * V a (q i))).symm

/-- Taking adjoints commutes with the tensor-power representation. -/
theorem copyMatrix_adjoint {I : Type*} (k : ℕ) (U : Matrix I I ℂ) :
    (copyMatrix k U)ᴴ = copyMatrix k Uᴴ := by
  ext p q
  simp only [copyMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

/-- The diagonal of a tensor power of identities is the identity of the joint basis. -/
theorem copyMatrix_one {I : Type*} [DecidableEq I] (k : ℕ) :
    copyMatrix k (1 : Matrix I I ℂ) = 1 := by
  ext p q
  simp only [copyMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst q
    simp
  · rw [ite_eq_right h]
    have hnot : ¬ ∀ i, p i = q i := fun he => h (funext he)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ite_eq_right hi]

/-- Applying the second-register Fourier gate separately to all copies is unitary. -/
theorem copyFourier_unitary (k : ℕ) :
    copyMatrix k (secondFourier (M := M) (N := N)) ∈
      Matrix.unitaryGroup (Fin k → Address M N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, copyMatrix_adjoint, copyMatrix_mul]
  have h := (Matrix.mem_unitaryGroup_iff').mp (secondFourier_unitary (M := M) (N := N))
  rw [Matrix.star_eq_conjTranspose] at h
  rw [h, copyMatrix_one]

/-- The state of the independently queried copies after discarding every value register and
Fourier transforming the cyclic register of each copy. -/
def fourierCopies {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    (f : Address M N → A) (k : ℕ) : Matrix (Fin k → Address M N) (Fin k → Address M N) ℂ :=
  copyMatrix k secondFourier *
    Matrix.traceRight (outerProduct (queriedCopies f k)) * (copyMatrix k secondFourier)ᴴ

/-- Conjugating the actual independently queried state is the tensor power of conjugating the
single-copy reduced state. -/
theorem fourierCopies_eq {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    [NeZero M] (s : ZMod N) (f : Address M N → A)
    (step : ∀ (b : ℕ) (hb : b + 1 < M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b + 1, hb⟩, x + s))
    (inj : Function.Injective (fun x => f (⟨0, NeZero.pos M⟩, x))) (k : ℕ) :
    fourierCopies f k = copyMatrix k (fourierDensity s) := by
  have h : Matrix.traceRight (outerProduct (queriedCopies f k)) = copyMatrix k (shiftDensity s) := by
    ext p q
    rw [forget_copies, source_preparation s f step inj]
    rfl
  rw [fourierCopies, h, copyMatrix_adjoint, copyMatrix_mul, copyMatrix_mul, fourierDensity]

/-- The product of coordinate characters is the character of the sum of the frequencies. -/
private theorem character_prod {ι : Type*} (indices : Finset ι) (t : ι → ZMod N) :
    (∏ i ∈ indices, ZMod.stdAddChar (t i)) = ZMod.stdAddChar (∑ i ∈ indices, t i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | insert i indices hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddChar.map_add_eq_mul]

/-- Equation (6) on the actual independently prepared state. Only equal frequency vectors retain
coherence, with the phase of the difference of the two modular dot products. -/
theorem fourierCopies_apply {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    [NeZero M] (s : ZMod N) (f : Address M N → A)
    (step : ∀ (b : ℕ) (hb : b + 1 < M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b + 1, hb⟩, x + s))
    (inj : Function.Injective (fun x => f (⟨0, NeZero.pos M⟩, x)))
    (k : ℕ) (p q : Fin k → Address M N) :
    fourierCopies f k p q =
      if (fun i => (p i).2) = (fun i => (q i).2) then
        (((M : ℂ) * N) ^ k)⁻¹ *
          ZMod.stdAddChar (s * (boxDot N M k (fun i => (p i).2) (fun i => (p i).1) -
            boxDot N M k (fun i => (q i).2) (fun i => (q i).1))) else 0 := by
  rw [fourierCopies_eq s f step inj]
  change (∏ i : Fin k, fourierDensity s (p i) (q i)) = _
  by_cases h : (fun i => (p i).2) = (fun i => (q i).2)
  · rw [ite_eq_left h]
    simp only [fourierDensity_apply, ite_eq_left (congrFun h _), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, character_prod,
      boxDot, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  · rw [ite_eq_right h]
    have hnot : ¬ ∀ i, (p i).2 = (q i).2 := fun he => h (funext he)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [fourierDensity_apply, ite_eq_right hi]

/-- Summing the diagonal entries over the block addresses gives a uniform frequency vector,
independent of the hidden shift. -/
theorem fourierCopies_frequency {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    [NeZero M] (s : ZMod N) (f : Address M N → A)
    (step : ∀ (b : ℕ) (hb : b + 1 < M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b + 1, hb⟩, x + s))
    (inj : Function.Injective (fun x => f (⟨0, NeZero.pos M⟩, x)))
    (k : ℕ) (x : Fin k → ZMod N) :
    (∑ b : Fin k → Fin M, fourierCopies f k (fun i => (b i, x i)) (fun i => (b i, x i))) =
      ((N : ℂ) ^ k)⁻¹ := by
  simp only [fourierCopies_apply s f step inj, ite_true, sub_self, mul_zero,
    AddChar.map_zero_eq_one, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hM : (M : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [mul_pow, mul_comm ((M : ℂ) ^ k), mul_inv_rev, mul_assoc, inv_mul_cancel₀ hM, mul_one]

end Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity
