/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import Mathlib.Basic.Complex.Basic
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One-query recovery of a hidden finite-field slope

[deBeaudrapCleveWatrous2002], Theorem 4 uses the reversible in-place action
`(x,y) ↦ (x,π(y+sx))`. Conjugating its first register by the additive-character Fourier
transform gives exact readout of the slope. The value-query encoding has a separate answer
register. Keeping the same preparation and first-register readout with that encoding gives
a nonzero wrong-label amplitude.

[Locked preprint](https://arxiv.org/abs/quant-ph/0011065v2)
-/

namespace Qatlib.Papers.HiddenLinear02.Quantum

open scoped BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

variable {F : Type*} [Field F]

/-- The hidden linear form evaluated at a query point. -/
def linearForm (s : F) (p : F × F) : F := p.2 + s * p.1

/-- The in-place oracle is a permutation of the two input registers. -/
def inPlace (s : F) (π : Equiv.Perm F) : Equiv.Perm (F × F) where
  toFun p := (p.1, π (linearForm s p))
  invFun p := (p.1, π.symm p.2 - s * p.1)
  left_inv := by rintro ⟨x, y⟩; simp [linearForm]
  right_inv := by rintro ⟨x, y⟩; simp [linearForm]

/-- A value-query oracle adds the same answer to a third register and preserves its input. -/
def addValue (s : F) (π : Equiv.Perm F) : Equiv.Perm ((F × F) × F) where
  toFun p := (p.1, p.2 + π (linearForm s p.1))
  invFun p := (p.1, p.2 - π (linearForm s p.1))
  left_inv := by rintro ⟨p, z⟩; simp
  right_inv := by rintro ⟨p, z⟩; simp

variable [Fintype F]

/-- The common normalization factor of the field Fourier columns. -/
noncomputable def fourierScale (F : Type*) [Fintype F] : ℂ :=
  (↑(Real.sqrt (Fintype.card F : ℝ)) : ℂ)⁻¹

/-- Multiplying two Fourier normalizations cancels the field cardinality. -/
theorem fourier_scale_sq_mul_card :
    fourierScale F * fourierScale F * (Fintype.card F : ℂ) = 1 := by
  have hcard : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (↑(Real.sqrt (Fintype.card F : ℝ)) : ℂ) *
      (↑(Real.sqrt (Fintype.card F : ℝ)) : ℂ) = (Fintype.card F : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hcard.le)
  rw [fourierScale, ← hsq, ← mul_inv, inv_mul_cancel₀]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hcard).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hcard).ne')

/-- The simultaneous Fourier preparation of the basis labels zero and one, with
the inverse transform on the second register. -/
noncomputable def prepared (χ : AddChar F ℂ) (p : F × F) : ℂ :=
  fourierScale F * fourierScale F * χ (-p.2)

/-- The inverse Fourier transform on the first register, with all other registers fixed. -/
noncomputable def inverseFirst {R : Type*} (χ : AddChar F ℂ)
    (v : F × R → ℂ) (p : F × R) : ℂ :=
  fourierScale F * ∑ x : F, χ (-(x * p.1)) * v (x, p.2)

/-- The forward Fourier transform on the first register. -/
noncomputable def forwardFirst {R : Type*} (χ : AddChar F ℂ)
    (v : F × R → ℂ) (p : F × R) : ℂ :=
  fourierScale F * ∑ x : F, χ (x * p.1) * v (x, p.2)

/-- The backward kernel uses the conjugates of the forward kernel's phases. -/
theorem char_neg_eq_conj (χ : AddChar F ℂ) (x : F) :
    χ (-x) = star (χ x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
  simp

/-- Orthogonality cancels all field Fourier columns with the wrong label. -/
private theorem sum_char_difference [DecidableEq F] (χ : AddChar F ℂ) (hχ : χ.IsPrimitive)
    (a b : F) :
    (∑ x : F, χ (x * (a - b))) = if a = b then (Fintype.card F : ℂ) else 0 := by
  simpa only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero]
    using (AddChar.sum_mulShift (a - b) hχ)

/-- For an additive character of a finite field, the Fourier transform followed by
its adjoint is the identity, including in the presence of a spectator register. -/
theorem inverse_first_forward_first [DecidableEq F] {R : Type*} (χ : AddChar F ℂ)
    (hχ : χ.IsPrimitive) (v : F × R → ℂ) (p : F × R) :
    inverseFirst χ (forwardFirst χ v) p = v p := by
  rcases p with ⟨a, r⟩
  calc
    inverseFirst χ (forwardFirst χ v) (a, r) = (fourierScale F * fourierScale F) *
        ∑ x : F, ∑ y : F, χ (x * (y - a)) * v (y, r) := by
      simp only [inverseFirst, forwardFirst, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_sub, AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.map_neg_eq_inv, mul_comm y x]
      ring
    _ = (fourierScale F * fourierScale F) *
        ∑ y : F, (∑ x : F, χ (x * (y - a))) * v (y, r) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = v (a, r) := by
      simp only [sum_char_difference χ hχ, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← mul_assoc, fourier_scale_sq_mul_card, one_mul]

/-- Output amplitudes when the prepared state is passed through one in-place query
and then inversely transformed on the first register. -/
noncomputable def inPlaceReadout (χ : AddChar F ℂ) (s : F) (π : Equiv.Perm F) :
    F × F → ℂ := inverseFirst χ (prepared χ ∘ (inPlace s π).symm)

/-- One in-place query puts every nonzero output amplitude at the correct first-register
label. The second-register state is a permuted normalized Fourier column. -/
theorem in_place_readout [DecidableEq F] (χ : AddChar F ℂ) (hχ : χ.IsPrimitive)
    (s : F) (π : Equiv.Perm F) (a b : F) :
    inPlaceReadout χ s π (a, b) =
      if a = s then fourierScale F * χ (-π.symm b) else 0 := by
  have hphase (x : F) :
      χ (-(x * a)) * prepared χ ((inPlace s π).symm (x, b)) =
        (fourierScale F * fourierScale F * χ (-π.symm b)) *
          χ (x * (s - a)) := by
    have h : -(x * a) + -(π.symm b - s * x) = -π.symm b + x * (s - a) := by ring
    have he := congrArg χ h
    simp only [AddChar.map_add_eq_mul] at he
    change χ (-(x * a)) * (fourierScale F * fourierScale F *
      χ (-(π.symm b - s * x))) = _
    calc
      _ = fourierScale F * fourierScale F *
          (χ (-(x * a)) * χ (-(π.symm b - s * x))) := by ring
      _ = _ := by rw [he]; ring
  simp only [inPlaceReadout, inverseFirst, Function.comp_apply, hphase,
    ← Finset.mul_sum, sum_char_difference χ hχ]
  by_cases h : a = s
  · subst a
    simp only [ite_true]
    calc
      _ = (fourierScale F * fourierScale F * (Fintype.card F : ℂ)) *
          (fourierScale F * χ (-π.symm b)) := by ring
      _ = _ := by rw [fourier_scale_sq_mul_card, one_mul]
  · simp [h, Ne.symm h]

/-- The squared norm of the output at a measured first-register label. -/
noncomputable def inPlaceProbability (χ : AddChar F ℂ) (s : F) (π : Equiv.Perm F)
    (a : F) : ℝ := ∑ b : F, ‖inPlaceReadout χ s π (a, b)‖ ^ 2

/-- Theorem 4 of the locked preprint, in amplitude semantics: the one-query protocol
returns the slope with probability one and all other labels with probability zero. -/
theorem in_place_probability [DecidableEq F] (χ : AddChar F ℂ) (hχ : χ.IsPrimitive)
    (s : F) (π : Equiv.Perm F) (a : F) :
    inPlaceProbability χ s π a = if a = s then 1 else 0 := by
  have hcard : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  unfold inPlaceProbability
  simp only [in_place_readout χ hχ]
  split_ifs with h
  · simp only [norm_mul, AddChar.norm_apply, mul_one, fourierScale, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hcard.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  · simp

/-- The Fourier preparation is a normalized two-register state. -/
theorem prepared_normalized (χ : AddChar F ℂ) : Normalized (prepared χ) := by
  have hcard : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ‖fourierScale F‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
    simp [fourierScale, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcard.le]
  unfold Normalized
  simp only [prepared, norm_mul, AddChar.norm_apply, mul_one, mul_pow, hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  field_simp

/-- A kernel acting on the first register, with identity action on the second. -/
def firstGate [DecidableEq F] (K : F → F → ℂ) : Matrix (F × F) (F × F) ℂ :=
  fun i j => if j.2 = i.2 then K i.1 j.1 else 0

omit [Field F] in
/-- Applying the first-register kernel sums over the first input label only. -/
private theorem first_gate_apply [DecidableEq F] (K : F → F → ℂ) (v : QState (F × F))
    (i : F × F) :
    ApplyGate (firstGate K) v i = ∑ x : F, K i.1 x * v (x, i.2) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, firstGate,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The first-register inverse Fourier matrix. -/
noncomputable def readoutGate [DecidableEq F] (χ : AddChar F ℂ) : Matrix (F × F) (F × F) ℂ :=
  firstGate fun a x => fourierScale F * χ (-(x * a))

/-- The inverse Fourier matrix acts by the amplitude readout transform. -/
theorem readout_gate_apply [DecidableEq F] (χ : AddChar F ℂ) (v : QState (F × F)) :
    ApplyGate (readoutGate χ) v = inverseFirst χ v := by
  funext i
  rw [readoutGate, first_gate_apply, inverseFirst, Finset.mul_sum]
  simp only [mul_assoc]

/-- The adjoint of the inverse Fourier matrix acts by the forward transform. -/
theorem readout_gate_adjoint_apply [DecidableEq F] (χ : AddChar F ℂ) (v : QState (F × F)) :
    ApplyGate (readoutGate χ).conjTranspose v = forwardFirst χ v := by
  have hscale : star (fourierScale F) = fourierScale F := by
    simp [fourierScale, RCLike.star_def]
  have hgate : (readoutGate χ).conjTranspose =
      firstGate (fun a x => fourierScale F * χ (x * a)) := by
    ext i j
    change star (if i.2 = j.2 then fourierScale F * χ (-(i.1 * j.1)) else 0) =
      if j.2 = i.2 then fourierScale F * χ (j.1 * i.1) else 0
    by_cases h : j.2 = i.2
    · simp only [ite_eq_left h, ite_eq_left h.symm, star_mul, hscale, char_neg_eq_conj,
        star_star, mul_comm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  funext i
  rw [hgate, first_gate_apply, forwardFirst, Finset.mul_sum]
  simp only [mul_assoc]

/-- Additive-character orthogonality makes the inverse Fourier readout unitary. -/
theorem readout_gate_unitary [DecidableEq F] (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) :
    readoutGate χ ∈ Matrix.unitaryGroup (F × F) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  have h := inverse_first_forward_first χ hχ (Ket j : QState (F × F)) i
  rw [← readout_gate_adjoint_apply, ← readout_gate_apply, ← applyGate_mul] at h
  simpa only [ApplyGate, Matrix.mulVec, dotProduct, Ket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply] using h

/-- Applying the in-place query matrix reindexes the input amplitudes by the inverse
permutation. -/
theorem in_place_gate_apply [DecidableEq F] (s : F) (π : Equiv.Perm F)
    (v : QState (F × F)) :
    ApplyGate (permMatrix (inPlace s π)) v = v ∘ (inPlace s π).symm := by
  let e := inPlace s π
  funext i
  have he (j : F × F) : i = e j ↔ j = e.symm i := by
    exact eq_comm.trans e.eq_symm_apply.symm
  simp only [ApplyGate, permMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    show inPlace s π = e from rfl, he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Function.comp_apply]

/-- The circuit after state preparation contains a single oracle query and the inverse
Fourier readout. -/
noncomputable def slopeCircuit [DecidableEq F] (χ : AddChar F ℂ) : Circuit (F × F) :=
  [.query, .gate (readoutGate χ)]

/-- The circuit run has exactly the amplitudes of the closed-form readout. -/
theorem slope_circuit_run [DecidableEq F] (χ : AddChar F ℂ) (s : F) (π : Equiv.Perm F) :
    Run (permMatrix (inPlace s π)) (slopeCircuit χ) (prepared χ) = inPlaceReadout χ s π := by
  simp only [slopeCircuit, Run, in_place_gate_apply, readout_gate_apply, inPlaceReadout]

/-- The protocol has normalized preparation and a unitary readout, executes one query,
and has Born weight one at the hidden slope. -/
theorem one_query_exact [DecidableEq F] (χ : AddChar F ℂ) (hχ : χ.IsPrimitive)
    (s : F) (π : Equiv.Perm F) :
    Normalized (prepared χ) ∧ IsUnitaryCircuit (slopeCircuit χ) ∧
      QueryCount (slopeCircuit χ) = 1 ∧
      (∑ b : F, ‖Run (permMatrix (inPlace s π)) (slopeCircuit χ) (prepared χ) (s, b)‖ ^ 2) =
        1 := by
  refine ⟨prepared_normalized χ, ?_, rfl, ?_⟩
  · simpa [slopeCircuit] using readout_gate_unitary χ hχ
  · rw [slope_circuit_run]
    change inPlaceProbability χ s π s = 1
    simp [in_place_probability χ hχ]

/-- The original preparation with a third register initialized at zero. -/
noncomputable def valuePrepared [DecidableEq F] (χ : AddChar F ℂ) (p : (F × F) × F) : ℂ :=
  if p.2 = 0 then prepared χ p.1 else 0

/-- Read out the first register after substituting one value query in the same experiment. -/
noncomputable def valueReadout [DecidableEq F] (χ : AddChar F ℂ) (s : F) (π : Equiv.Perm F)
    (a b z : F) : ℂ :=
  inverseFirst χ (fun p : F × (F × F) =>
    valuePrepared χ ((addValue s π).symm ((p.1, p.2.1), p.2.2))) (a, b, z)

/-- With identity output labels and a nonzero slope, the zero outcome has a nonzero
amplitude at second-register label zero and answer-register label zero. Thus the
in-place exact-readout identity does not extend to the value-query substitution. -/
theorem value_readout_wrong_label [DecidableEq F] (χ : AddChar F ℂ) {s : F} (hs : s ≠ 0) :
    valueReadout χ s (Equiv.refl F) 0 0 0 ≠ 0 := by
  have h (x : F) : valuePrepared χ ((addValue s (Equiv.refl F)).symm ((x, 0), 0)) =
      if x = 0 then fourierScale F * fourierScale F else 0 := by
    change (if 0 - (0 + s * x) = 0 then prepared χ (x, 0) else 0) = _
    simp [hs, prepared]
  simp only [valueReadout, inverseFirst, h, mul_zero, neg_zero, AddChar.map_zero_eq_one,
    one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hscale : fourierScale F ≠ 0 := by
    intro hz
    have hnorm := fourier_scale_sq_mul_card (F := F)
    simp [hz] at hnorm
  exact mul_ne_zero hscale (mul_ne_zero hscale hscale)

end Qatlib.Papers.HiddenLinear02.Quantum
