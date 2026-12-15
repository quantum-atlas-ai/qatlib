/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.NumberTheory.GaussSum
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Trace Fourier transform and Gauss eigenphase

On a finite field over its prime field, the standard additive character composed with
the field trace gives the Fourier kernel. A nontrivial multiplicative character gives
a unit state with zero amplitude at zero. The Fourier transform sends it to the inverse
character state times the normalized Gauss sum. A squared-character diagonal, completed
by a unit phase at zero, turns this into a unitary eigenphase identity.

This is the exact matrix model of [VanDamSeroussi2002], Algorithm 1.
The arithmetic implementation of the Fourier and character gates is a separate access model.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexConjugate
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

namespace Qatlib.Concepts.FiniteFieldAlgo.GaussSums

variable {K : Type*} [Field K] [Fintype K]

/-- The standard prime-field additive character evaluated on the field trace. -/
def traceCharacter (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) K] : AddChar K ℂ := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  exact ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) K).toAddMonoidHom

/-- The trace character has trivial annihilator, by nondegeneracy of the trace pairing
and injectivity of the standard prime-field character. -/
theorem trace_character_primitive (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) K] :
    (traceCharacter (K := K) p).IsPrimitive := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  intro a ha h
  apply ha
  apply (traceForm_nondegenerate (ZMod p) K).1 a
  intro b
  rw [Algebra.traceForm_apply]
  have hb := congrArg (fun ψ : AddChar K ℂ => ψ b) h
  apply ZMod.injective_stdAddChar (N := p)
  simpa [traceCharacter, AddChar.mulShift_apply, mul_comm] using hb

/-- The field Fourier matrix with the positive additive-character convention and frequency
multiplier `β`. Use the trace character for the finite-field trace QFT. -/
def fieldFourier (ψ : AddChar K ℂ) (β : K) : Matrix K K ℂ :=
  fun y x => ψ (β * y * x) / (Real.sqrt (Fintype.card K : ℝ) : ℂ)

/-- A primitive additive character at nonzero frequency gives orthonormal Fourier rows
on the entire field, including the zero row. -/
theorem field_fourier_unitary [DecidableEq K] {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {β : K} (hβ : β ≠ 0) : fieldFourier ψ β ∈ Matrix.unitaryGroup K ℂ := by
  have hq : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (Real.sqrt (Fintype.card K : ℝ) : ℂ) ^ 2 = (Fintype.card K : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card K))
  rw [Matrix.mem_unitaryGroup_iff]
  apply Matrix.ext
  intro y z
  simp only [Matrix.mul_apply, Matrix.star_apply, fieldFourier, star_div₀,
    Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← pow_two]
  rw [← Finset.sum_div, hs]
  have hsum : (∑ x : K, ψ (β * y * x) * conj (ψ (β * z * x))) =
      ∑ x : K, ψ (x * (β * (y - z))) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hsum, AddChar.sum_mulShift _ hψ]
  by_cases h : y = z
  · simp [h, hq, Matrix.one_apply]
  · simp [h, hβ, sub_ne_zero.mpr h]

/-- The multiplicative-character state with `card K - 1` equal-modulus nonzero coordinates. -/
def characterKet (χ : MulChar K ℂ) : K → ℂ :=
  fun x => χ x / (Real.sqrt ((Fintype.card K - 1 : ℕ) : ℝ) : ℂ)

/-- At each nonzero input, a complex multiplicative character has modulus one. -/
private theorem character_norm (χ : MulChar K ℂ) (x : K) (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  have h : star (χ x) * χ x = 1 := by
    rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)
  have hs : ‖χ x‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast (Complex.normSq_eq_conj_mul_self (z := χ x)).trans h
  nlinarith [norm_nonneg (χ x)]

/-- Dividing the zero-extended character by `√(card K - 1)` gives a unit Euclidean vector. -/
theorem character_ket_unit (χ : MulChar K ℂ) :
    ‖toEuclidean_fromVec (characterKet χ)‖ = 1 := by
  classical
  apply (normalized_iff_norm_toEuclidean_fromVec _).mp
  change (∑ x : K, ‖characterKet χ x‖ ^ 2) = 1
  have hn : 0 < Fintype.card K - 1 := by have := Fintype.one_lt_card (α := K); omega
  have hq : ((Fintype.card K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm (x : K) : ‖characterKet χ x‖ ^ 2 =
      if x = 0 then 0 else (((Fintype.card K - 1 : ℕ) : ℝ))⁻¹ := by
    by_cases hx : x = 0
    · simp [hx, characterKet, MulChar.map_zero]
    · simp [hx, characterKet, character_norm χ x hx, Real.sq_sqrt, one_div]
  simp_rw [hterm]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
  simp only [ite_eq_left, add_zero]
  calc
    _ = ∑ _x ∈ Finset.univ.erase (0 : K), (((Fintype.card K - 1 : ℕ) : ℝ))⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      exact ite_eq_right (Finset.ne_of_mem_erase hx)
    _ = 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), hq]

/-- The Fourier transform of a nontrivial character ket is the inverse-character ket
scaled by the Gauss sum divided by the square root of the field size. -/
theorem field_fourier_character (χ : MulChar K ℂ) (hχ : χ ≠ 1) (ψ : AddChar K ℂ) (β : K) :
    fieldFourier ψ β *ᵥ characterKet χ =
      (_root_.gaussSum χ (ψ.mulShift β) / (Real.sqrt (Fintype.card K : ℝ) : ℂ)) •
        characterKet χ⁻¹ := by
  funext y
  have hsum : (∑ x : K, ψ (β * y * x) * χ x) =
      χ⁻¹ y * _root_.gaussSum χ (ψ.mulShift β) := by
    by_cases hy : y = 0
    · simp [hy, MulChar.map_zero, MulChar.sum_eq_zero_of_ne_one hχ]
    · let u : Kˣ := Units.mk0 y hy
      simpa only [_root_.gaussSum, AddChar.mulShift_apply, mul_assoc, mul_left_comm,
        mul_comm, Units.val_mk0, u] using
        (gaussSum_mulShift_eq χ (ψ.mulShift β) u)
  simp only [Matrix.mulVec, dotProduct, fieldFourier, characterKet, Pi.smul_apply, smul_eq_mul,
    div_mul_div_comm, ← Finset.sum_div]
  rw [hsum]
  ring

/-- The squared-character diagonal uses the identity phase on the zero basis vector. -/
def characterDiagonal [DecidableEq K] (χ : MulChar K ℂ) : Matrix K K ℂ :=
  Matrix.diagonal fun y => if y = 0 then 1 else χ y ^ 2

/-- The squared-character diagonal is unitary on the full field register. -/
theorem character_diagonal_unitary [DecidableEq K] (χ : MulChar K ℂ) :
    characterDiagonal χ ∈ Matrix.unitaryGroup K ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [characterDiagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  apply Matrix.diagonal_eq_one.mpr
  funext y
  change (if y = 0 then (1 : ℂ) else χ y ^ 2) *
    star (if y = 0 then (1 : ℂ) else χ y ^ 2) = 1
  by_cases hy : y = 0
  · simp [hy]
  · simp only [hy, ite_false, star_pow, ← mul_pow]
    rw [MulChar.star_apply', ← MulChar.mul_apply, mul_inv_cancel]
    simp [MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)]

/-- The full Gauss-phase unitary consists of the positive Fourier transform followed by
the squared-character phase gate. -/
def gaussPhaseGate [DecidableEq K] (χ : MulChar K ℂ) (ψ : AddChar K ℂ) (β : K) :
    Matrix K K ℂ := characterDiagonal χ * fieldFourier ψ β

/-- The two exact gates compose to a unitary when the trace Fourier kernel is nondegenerate. -/
theorem gauss_phase_gate_unitary [DecidableEq K] (χ : MulChar K ℂ)
    {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {β : K} (hβ : β ≠ 0) :
    gaussPhaseGate χ ψ β ∈ Matrix.unitaryGroup K ℂ :=
  mul_mem (character_diagonal_unitary χ) (field_fourier_unitary hψ hβ)

/-- The normalized Gauss sum at frequency `β`, used as the eigenvalue on the character ket. -/
def gaussEigenvalue (χ : MulChar K ℂ) (ψ : AddChar K ℂ) (β : K) : ℂ :=
  _root_.gaussSum χ (ψ.mulShift β) / (Real.sqrt (Fintype.card K : ℝ) : ℂ)

/-- The character ket is an eigenvector of the full Gauss-phase gate, including its zero
coordinate. Nontriviality of the character is used to eliminate the Fourier amplitude at zero. -/
theorem gauss_phase_gate_eigen [DecidableEq K] (χ : MulChar K ℂ) (hχ : χ ≠ 1)
    (ψ : AddChar K ℂ) (β : K) :
    gaussPhaseGate χ ψ β *ᵥ characterKet χ = gaussEigenvalue χ ψ β • characterKet χ := by
  rw [gaussPhaseGate, ← Matrix.mulVec_mulVec, field_fourier_character χ hχ, Matrix.mulVec_smul]
  congr 1
  funext y
  simp only [characterDiagonal, Matrix.mulVec_diagonal, characterKet]
  by_cases hy : y = 0
  · simp [hy, MulChar.map_zero]
  · rw [ite_eq_right hy, ← mul_div_assoc, pow_two, mul_assoc, ← MulChar.mul_apply, mul_inv_cancel,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hy), mul_one]

/-- A nontrivial multiplicative character at nonzero frequency has Gauss magnitude
equal to the square root of the field size. -/
theorem field_gauss_sum_norm (χ : MulChar K ℂ) (hχ : χ ≠ 1) {ψ : AddChar K ℂ}
    (hψ : ψ.IsPrimitive) {β : K} (hβ : β ≠ 0) :
    ‖_root_.gaussSum χ (ψ.mulShift β)‖ = Real.sqrt (Fintype.card K : ℝ) := by
  have hp : (ψ.mulShift β).IsPrimitive := by
    intro a ha
    simpa only [AddChar.mulShift_mulShift] using hψ (mul_ne_zero hβ ha)
  have hg := gaussSum_mul_gaussSum_eq_card hχ hp
  rw [← star_gaussSum_eq] at hg
  have hs : ‖_root_.gaussSum χ (ψ.mulShift β)‖ ^ 2 = (Fintype.card K : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast (Complex.normSq_eq_conj_mul_self (z := _root_.gaussSum χ (ψ.mulShift β))).trans
      ((mul_comm _ _).trans hg)
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

/-- The normalized Gauss sum is on the complex unit circle. -/
theorem gauss_eigenvalue_norm (χ : MulChar K ℂ) (hχ : χ ≠ 1) {ψ : AddChar K ℂ}
    (hψ : ψ.IsPrimitive) {β : K} (hβ : β ≠ 0) : ‖gaussEigenvalue χ ψ β‖ = 1 := by
  rw [gaussEigenvalue, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    field_gauss_sum_norm χ hχ hψ hβ]
  exact div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'

/-- Uncontrolled application leaves the pure-state density matrix unchanged, even when
the Gauss eigenvalue is a nontrivial phase. -/
theorem gauss_uncontrolled_density [DecidableEq K] (χ : MulChar K ℂ) (hχ : χ ≠ 1)
    {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {β : K} (hβ : β ≠ 0) :
    outerProduct (gaussPhaseGate χ ψ β *ᵥ characterKet χ) = outerProduct (characterKet χ) := by
  let g := gaussEigenvalue χ ψ β
  have hg : g * conj g = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      show ‖g‖ = 1 from gauss_eigenvalue_norm χ hχ hψ hβ]
    norm_num
  rw [gauss_phase_gate_eigen χ hχ]
  apply Matrix.ext
  intro i j
  simp only [outerProduct_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  change (g * characterKet χ i) * (conj g * conj (characterKet χ j)) = _
  rw [mul_mul_mul_comm, hg, one_mul]

end Qatlib.Concepts.FiniteFieldAlgo.GaussSums
