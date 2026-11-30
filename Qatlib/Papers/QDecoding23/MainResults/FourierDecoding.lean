/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QDecoding23.MainResults.CharAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fourier identities for quantum decoding

For a primitive additive character of a finite field, the normalized Fourier transform
preserves Euclidean norm. Its action on a q-ary symmetric noise state exchanges the
noise parameter with its Fourier dual. Summing translations over a linear code
restricts the transform to the dual code, as in [QDecoding23], Proposition 11.
These amplitude identities do not assume a decoder, a circuit, or a random code.
See [the fixed preprint](https://arxiv.org/abs/2310.20651v1).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Qatlib.Papers.QDecoding23.MainResults
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.QDecoding23.MainResults

variable {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] {ψ : AddChar 𝔽 ℂ} {n : ℕ}

/-- Summing the character indexed by a frequency over a linear code gives the code
cardinality on the dual code and zero elsewhere. Primitivity and closure under field
scaling identify the annihilator of the additive character with the bilinear dual. -/
theorem sum_code_char (hψ : ψ.IsPrimitive) (C : Submodule 𝔽 (FVec 𝔽 n))
    (y : FVec 𝔽 n) [Fintype C] [Decidable (y ∈ dualCode C)] :
    (∑ c : C, charFun ψ (c : FVec 𝔽 n) y) =
      if y ∈ dualCode C then (Fintype.card C : ℂ) else 0 := by
  let χ : AddChar C ℂ :=
    (gchar (ψ := ψ) y).compAddMonoidHom C.subtype.toAddMonoidHom
  have hχ (c : C) : χ c = charFun ψ (c : FVec 𝔽 n) y :=
    charFun_comm y c
  have hiff : χ = 0 ↔ y ∈ dualCode C := by
    constructor
    · intro h c hc
      by_contra hcy
      obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (hψ hcy)
      have he := hχ ⟨t • c, C.smul_mem t hc⟩
      rw [h] at he
      change 1 = ψ (dotBilin (t • c) y) at he
      have hp : dotBilin (t • c) y = dotBilin c y * t := by
        simp only [dotBilin, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      apply ht
      rw [AddChar.mulShift_apply, ← hp, ← he]
    · intro hy
      ext c
      rw [hχ]
      change ψ (dotBilin (c : FVec 𝔽 n) y) = 1
      rw [hy c c.property, AddChar.map_zero_eq_one]
  classical
  simp_rw [← hχ]
  rw [AddChar.sum_eq_ite, ite_cond_congr (propext hiff)]

/-- The normalized finite-field Fourier transform preserves the complex inner product
of arbitrary amplitude vectors. The normalization uses the full ambient cardinality. -/
theorem qft_preserves_inner (hψ : ψ.IsPrimitive) (f g : QState (FVec 𝔽 n)) :
    Inner (qft ψ f) (qft ψ g) = Inner f g := by
  classical
  let s : ℂ := (qftScale 𝔽 n : ℂ)
  have hs : (starRingEnd ℂ) s * s * (Fintype.card 𝔽 : ℂ) ^ n = 1 := by
    have hpos : 0 < (Fintype.card 𝔽 : ℝ) ^ n := by positivity
    have h : qftScale 𝔽 n * qftScale 𝔽 n * (Fintype.card 𝔽 : ℝ) ^ n = 1 := by
      unfold qftScale
      rw [← pow_two, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    dsimp only [s]
    rw [Complex.conj_ofReal]
    have h' := congrArg Complex.ofReal h
    push_cast at h'
    exact h'
  have hsum (x z : FVec 𝔽 n) :
      (∑ y : FVec 𝔽 n, (starRingEnd ℂ) (charFun ψ x y) * charFun ψ z y) =
        (Fintype.card 𝔽 : ℂ) ^ n * (if z = x then 1 else 0) := by
    simpa only [mul_comm] using charFun_orthogonality hψ z x
  change (∑ y, (starRingEnd ℂ) (s * ∑ x, charFun ψ x y * f x) *
    (s * ∑ z, charFun ψ z y * g z)) = ∑ x, (starRingEnd ℂ) (f x) * g x
  simp only [map_mul, map_sum]
  calc
    _ = ∑ y : FVec 𝔽 n, ∑ x : FVec 𝔽 n, ∑ z : FVec 𝔽 n,
          ((starRingEnd ℂ) s * s * ((starRingEnd ℂ) (f x) * g z)) *
            ((starRingEnd ℂ) (charFun ψ x y) * charFun ψ z y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ x : FVec 𝔽 n, ∑ z : FVec 𝔽 n,
          ((starRingEnd ℂ) s * s * ((starRingEnd ℂ) (f x) * g z)) *
            ∑ y : FVec 𝔽 n, (starRingEnd ℂ) (charFun ψ x y) * charFun ψ z y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [hsum, ite_eq_left rfl, mul_one]
        linear_combination ((starRingEnd ℂ) (f x) * g x) * hs
      · intro z _ hzx
        rw [hsum, ite_eq_right hzx, mul_zero, mul_zero]
      · simp

/-- Plancherel's identity for the Euclidean norm on the complex amplitude space. -/
theorem qft_preserves_euclidean_norm (hψ : ψ.IsPrimitive) (f : QState (FVec 𝔽 n)) :
    ‖(WithLp.toLp 2 (qft ψ f) : EuclideanSpace ℂ (FVec 𝔽 n))‖ =
      ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (FVec 𝔽 n))‖ := by
  have h := congrArg Complex.re (qft_preserves_inner hψ f f)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa only [EuclideanSpace.norm_sq_eq, inner_self, Complex.re_sum,
    Complex.ofReal_re] using h

/-- The Fourier transform of a codeword superposition of translates of an arbitrary
amplitude function is the Fourier transform of that function restricted to the dual
code and multiplied by the code cardinality. The common scalar can in particular be
the inverse square root of the squared norm of the superposition. -/
theorem qft_code_superposition (hψ : ψ.IsPrimitive) (C : Submodule 𝔽 (FVec 𝔽 n))
    [Fintype C] (f : QState (FVec 𝔽 n)) (a : ℂ) (y : FVec 𝔽 n)
    [Decidable (y ∈ dualCode C)] :
    qft ψ (fun x => a * ∑ c : C, shiftOp (c : FVec 𝔽 n) f x) y =
      if y ∈ dualCode C then a * (Fintype.card C : ℂ) * qft ψ f y else 0 := by
  have hlinear :
      qft ψ (fun x => a * ∑ c : C, shiftOp (c : FVec 𝔽 n) f x) y =
        a * ∑ c : C, qft ψ (shiftOp (c : FVec 𝔽 n) f) y := by
    unfold qft
    simp_rw [mul_left_comm _ a, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by
      exact Finset.sum_congr rfl fun x _ => by ring
  rw [hlinear]
  simp_rw [prop10_qft_comp_shift, phaseOp, charFun_comm (ψ := ψ) y]
  rw [← Finset.sum_mul, sum_code_char hψ C y]
  split <;> simp_all [mul_assoc]

section SingleSymbol

variable [DecidableEq 𝔽]

/-- A length-one q-ary noise vector uses the same amplitudes as the field-indexed
single-symbol state, via the unique coordinate of the word. -/
private theorem noise_apply (τ : ℝ) (b y : FVec 𝔽 1) :
    qaryUsdState τ (b 0) (y 0) =
      if y = b then (Real.sqrt (1 - τ) : ℂ)
        else (Real.sqrt (τ / ((Fintype.card 𝔽 : ℝ) - 1)) : ℂ) := by
  have h : y 0 = b 0 ↔ y = b := ⟨fun h => funext fun i => by fin_cases i; exact h,
    fun h => congrFun h 0⟩
  simp only [qaryUsdState, h]

/-- The Fourier dual of the unshifted q-ary symmetric noise state is the
q-ary symmetric state with the paper's dual parameter. This includes zero noise
and the uniform-amplitude endpoint. -/
theorem qft_single_symbol_noise (hψ : ψ.IsPrimitive) (τ : ℝ)
    (hτ : 0 ≤ τ) (hmax : τ ≤ (Fintype.card 𝔽 - 1 : ℝ) / Fintype.card 𝔽)
    (y : FVec 𝔽 1) :
    qft ψ (fun x : FVec 𝔽 1 => qaryUsdState τ (0 : 𝔽) (x 0)) y =
      qaryUsdState (perpProb (Fintype.card 𝔽) τ) (0 : 𝔽) (y 0) := by
  classical
  let q : ℝ := Fintype.card 𝔽
  let a := Real.sqrt (1 - τ)
  let b := Real.sqrt (τ / (q - 1))
  let r := Real.sqrt q
  change τ ≤ (q - 1) / q at hmax
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card (α := 𝔽))
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hr : 0 < r := Real.sqrt_pos.2 hq0
  have ht1 : 0 ≤ 1 - τ := sub_nonneg.mpr (hmax.trans (by
    rw [div_le_iff₀ hq0, one_mul]
    linarith))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hq1]
    nlinarith [(le_div_iff₀ hq0).mp hmax]
  have ha2 : a ^ 2 = 1 - τ := Real.sq_sqrt ht1
  have hb2 : b ^ 2 = τ / (q - 1) := Real.sq_sqrt (div_nonneg hτ hq1.le)
  have hbmass : b ^ 2 * (q - 1) = τ :=
    (eq_div_iff hq1.ne').mp hb2
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq0.le
  have hd : perpProb q τ = (q - 1) * (a - b) ^ 2 / q := by
    have hroot : Real.sqrt τ = Real.sqrt (q - 1) * b := by
      rw [← Real.sqrt_mul hq1.le, mul_div_cancel₀ _ hq1.ne']
    unfold perpProb
    rw [Real.sqrt_mul hq1.le, hroot]
    change (Real.sqrt (q - 1) * a - Real.sqrt (q - 1) * b) ^ 2 / q = _
    rw [← mul_sub, mul_pow, Real.sq_sqrt hq1.le]
  have hmass : ((a + (q - 1) * b) / r) ^ 2 + perpProb q τ = 1 := by
    rw [hd, div_pow, hr2, ← add_div, div_eq_iff hq0.ne', one_mul]
    linear_combination q * ha2 + q * hbmass
  have hzero : Real.sqrt (1 - perpProb q τ) = (a + (q - 1) * b) / r := by
    rw [show 1 - perpProb q τ = ((a + (q - 1) * b) / r) ^ 2 by linarith [hmass]]
    exact Real.sqrt_sq (by positivity)
  have hnonzero : Real.sqrt (perpProb q τ / (q - 1)) = (a - b) / r := by
    have hs : ((a - b) / r) ^ 2 = perpProb q τ / (q - 1) := by
      rw [div_pow, hr2, hd]
      field_simp
    rw [← hs, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hab) hr.le)]
  have hchar : (∑ x : FVec 𝔽 1, charFun ψ x y) = if y = 0 then (q : ℂ) else 0 := by
    have h := AddChar.sum_eq_ite (gchar (ψ := ψ) y)
    simp_rw [gchar_apply, charFun_comm (ψ := ψ) y] at h
    rw [h]
    by_cases hy : y = 0
    · subst y
      simp [gchar_zero, FVec, q]
    · rw [ite_eq_right hy, ite_eq_right (gchar_ne_zero hψ hy)]
  have hsum :
      (∑ x : FVec 𝔽 1, charFun ψ x y * qaryUsdState τ (0 : 𝔽) (x 0)) =
        ((a : ℂ) - (b : ℂ)) + (∑ x : FVec 𝔽 1, charFun ψ x y) * (b : ℂ) := by
    rw [Finset.sum_mul]
    have hx (x : FVec 𝔽 1) :
        charFun ψ x y * qaryUsdState τ (0 : 𝔽) (x 0) =
          (if x = 0 then (a : ℂ) - (b : ℂ) else 0) + charFun ψ x y * (b : ℂ) := by
      rw [← show (0 : FVec 𝔽 1) 0 = (0 : 𝔽) from rfl, noise_apply]
      split
      · next h => subst x; simp [charFun, a]
      · simp [b, q]
    simp_rw [hx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [qft, hsum, hchar, ← show (0 : FVec 𝔽 1) 0 = (0 : 𝔽) from rfl, noise_apply]
  have hscale : qftScale 𝔽 1 = r⁻¹ := by simp [qftScale, r, q]
  rw [hscale]
  change ((r⁻¹ : ℝ) : ℂ) * ((↑a - ↑b) + (if y = 0 then (q : ℂ) else 0) * ↑b) =
    if y = 0 then (Real.sqrt (1 - perpProb q τ) : ℂ)
      else (Real.sqrt (perpProb q τ / (q - 1)) : ℂ)
  split <;> simp only [hzero, hnonzero, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_one] <;> ring

/-- The Fourier transform of a translated q-ary symmetric noise state has the
same dual amplitudes as the unshifted state, with the shift character as its phase. -/
theorem qft_shifted_single_symbol_noise (hψ : ψ.IsPrimitive) (τ : ℝ)
    (hτ : 0 ≤ τ) (hmax : τ ≤ (Fintype.card 𝔽 - 1 : ℝ) / Fintype.card 𝔽)
    (c y : FVec 𝔽 1) :
    qft ψ (fun x : FVec 𝔽 1 => qaryUsdState τ (c 0) (x 0)) y =
      charFun ψ y c * qaryUsdState (perpProb (Fintype.card 𝔽) τ) (0 : 𝔽) (y 0) := by
  have hshift :
      (fun x : FVec 𝔽 1 => qaryUsdState τ (c 0) (x 0)) =
        shiftOp c (fun x : FVec 𝔽 1 => qaryUsdState τ (0 : 𝔽) (x 0)) := by
    funext x
    simp [shiftOp, qaryUsdState, sub_eq_zero]
  rw [hshift, prop10_qft_comp_shift, phaseOp, qft_single_symbol_noise hψ τ hτ hmax]

end SingleSymbol

end Qatlib.Papers.QDecoding23.MainResults
