/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSLWEISIS25.MainResults.FourierCalculations
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Fourier interference in the forward reduction

We prove Parseval's identity for the normalized Fourier transform used in
[ChaillouxHermouet2025SLWE], §2.1, and the interference and average success bounds
of §4.3 ([arXiv v2](https://arxiv.org/html/2510.06097v2#S4.SS3)).
The success bound takes the Fourier amplitudes of the error in the zero-ancilla
branch and the per-syndrome measurement inequalities as input. It covers the
probability analysis of Theorem 4.1 from these hypotheses. Circuit construction,
symmetrization of the solver, and running time are outside its scope.
-/

open scoped BigOperators
open Finset
open Qatlib.Papers.QSLWEISIS25.MainResults

namespace Qatlib.Papers.QSLWEISIS25

variable {q n m : ℕ} [NeZero q]

/-- Conjugating a character value reverses its frequency. -/
private theorem star_dotChar {k : ℕ} (y s : Vec q k) :
    star (dotChar y s) = dotChar (-y) s := by
  rw [dotChar_neg]
  exact (AddChar.inv_apply_eq_conj (dotChar y) s).symm

/-- The phase character at any frequency has unit modulus. -/
private theorem norm_dotChar {k : ℕ} (y s : Vec q k) : ‖dotChar y s‖ = 1 := by
  rw [dotChar_apply, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- The paper's normalized Fourier transform preserves the squared Euclidean norm of
every amplitude vector, including vectors that are not normalized. -/
theorem state_norm_sq_dft (f : Vec q m → ℂ) : stateNormSq (dft f) = stateNormSq f := by
  have hscale : (sqrtVol q m)⁻¹ * star (sqrtVol q m)⁻¹ = ((q : ℂ) ^ m)⁻¹ := by
    rw [show star (sqrtVol q m)⁻¹ = (sqrtVol q m)⁻¹ by simp [sqrtVol],
      ← mul_inv, sqrtVol_mul_self]
  have hphase (x v w : Vec q m) :
      dotChar x v * star (dotChar x w) = dotChar x (v - w) := by
    rw [star_dotChar, dotChar_neg, dotChar_sub_right]
  apply Complex.ofReal_injective
  simp only [stateNormSq, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
  calc
    (∑ x, dft f x * star (dft f x)) =
        ((q : ℂ) ^ m)⁻¹ * ∑ x : Vec q m, ∑ v : Vec q m, ∑ w : Vec q m,
          (dotChar x v * star (dotChar x w)) * (f v * star (f w)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold dft
      rw [star_mul, mul_comm (star (∑ v, dotChar x v * f v)), mul_mul_mul_comm, hscale]
      congr 1
      simp only [star_sum, sum_mul_sum, star_mul]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
    _ = ((q : ℂ) ^ m)⁻¹ * ∑ v : Vec q m, ∑ w : Vec q m,
          (∑ x : Vec q m, dotChar x (v - w)) * (f v * star (f w)) := by
      simp_rw [hphase, sum_mul]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, f x * star (f x) := by
      simp_rw [sum_dotChar_freq, sub_eq_zero]
      have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
      simp [ite_mul, mul_sum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hq)]

/-- The modulus of a coordinate-restricted overlap is at most the product
of the Euclidean norms on those coordinates. -/
private theorem norm_sum_mul_star_le {X : Type*} (T : Finset X) (a b : X → ℂ) :
    ‖∑ x ∈ T, a x * star (b x)‖ ≤
      √(∑ x ∈ T, ‖a x‖ ^ 2) * √(∑ x ∈ T, ‖b x‖ ^ 2) := by
  calc
    _ ≤ ∑ x ∈ T, ‖a x * star (b x)‖ := norm_sum_le _ _
    _ = ∑ x ∈ T, ‖a x‖ * ‖b x‖ := by simp
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The accepted Fourier interference is bounded uniformly over secrets by
`√η` (Lemma 2). Here `η` is the excluded Fourier mass, and each supplied
zero-ancilla error vector has norm at most one and is orthogonal to the
corresponding ideal Fourier state. The syndrome sum is flattened using
`y = A x` on each fiber. -/
theorem norm_fourier_interference_le
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (f : Vec q m → ℂ)
    (T : Finset (Vec q m)) (z : Secret q n → Vec q m → ℂ) (η : ℝ)
    (hf : stateNormSq f = 1) (hT : ∑ x ∈ T, ‖fhat f x‖ ^ 2 = 1 - η)
    (hz : ∀ s, stateNormSq (z s) ≤ 1)
    (horth : ∀ s, ∑ x, psiHat A f s x * star (z s x) = 0) :
    ∀ s, ‖∑ x ∈ T, psiHat A f s x * star (z s x)‖ ≤ √η := by
  classical
  intro s
  have hphase (x : Vec q m) : ‖psiHat A f s x‖ = ‖fhat f x‖ := by
    rw [psiHat_apply, norm_mul, norm_dotChar, one_mul]
  have hmass : ∑ x ∈ Tᶜ, ‖psiHat A f s x‖ ^ 2 = η := by
    simp_rw [hphase]
    have he := sum_compl_add_sum T (fun x => ‖fhat f x‖ ^ 2)
    change _ + _ = stateNormSq (dft f) at he
    rw [state_norm_sq_dft, hf, hT] at he
    linarith
  have hsplit := sum_compl_add_sum T (fun x => psiHat A f s x * star (z s x))
  rw [horth s] at hsplit
  rw [eq_neg_of_add_eq_zero_right hsplit, norm_neg]
  calc
    _ ≤ √η * √(∑ x ∈ Tᶜ, ‖z s x‖ ^ 2) := by
      simpa only [hmass] using norm_sum_mul_star_le Tᶜ (psiHat A f s) (z s)
    _ ≤ √η * 1 := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg η)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sq_nonneg _)).trans (hz s))
    _ = _ := mul_one _

/-- Dropping the error energy in a squared complex amplitude leaves a signed
interference term and the scaled ideal energy. -/
private theorem norm_sq_add_lower (a b : ℝ) (u v : ℂ) :
    a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * (u * star v).re ≤
      ‖(a : ℂ) * u + (b : ℂ) * v‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
  nlinarith only [sq_nonneg (b * v.re), sq_nonneg (b * v.im)]

/-- Averaging the per-syndrome zero-ancilla measurement lower bounds gives the
success probability bound in Theorem 4.1. The hypothesis `hread` is the
measurement inequality of Lemma 1 for the supplied amplitude family. -/
theorem average_success_ge
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (f : Vec q m → ℂ)
    (T : Finset (Vec q m)) (z : Secret q n → Vec q m → ℂ)
    (p η : ℝ) (success : Secret q n → ℝ)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hf : stateNormSq f = 1) (hT : ∑ x ∈ T, ‖fhat f x‖ ^ 2 = 1 - η)
    (hz : ∀ s, stateNormSq (z s) ≤ 1)
    (horth : ∀ s, ∑ x, psiHat A f s x * star (z s x) = 0)
    (hread : ∀ y, (∑ x ∈ T.filter (fun x => A.mulVec x = y),
      ‖((√p * √((q : ℝ) ^ n) : ℝ) : ℂ) * fhat f x +
        ((√(1 - p) / √((q : ℝ) ^ n) : ℝ) : ℂ) *
          ∑ s, dotChar (-y) s * z s x‖ ^ 2) ≤ success y) :
    p * (1 - η) - 2 * √(p * (1 - p) * η) ≤
      (∑ y, success y) / (q : ℝ) ^ n := by
  classical
  let N : ℝ := (q : ℝ) ^ n
  let a : ℝ := √p * √N
  let b : ℝ := √(1 - p) / √N
  have hN : 0 < N := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) _
  have hcard : (Fintype.card (Secret q n) : ℝ) = N := by simp [N, Secret, ZMod.card]
  have ha : a ^ 2 = p * N := by
    simp [a, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hN.le]
  have hab : a * b = √(p * (1 - p)) := by
    rw [Real.sqrt_mul hp]
    dsimp [a, b]
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hN).ne']
  let overlap (s : Secret q n) : ℂ := ∑ x ∈ T, psiHat A f s x * star (z s x)
  have hre (s : Secret q n) : -√η ≤ (overlap s).re := by
    have hb := norm_fourier_interference_le A f T z η hf hT hz horth s
    linarith [Complex.abs_re_le_norm (overlap s), neg_abs_le (overlap s).re]
  have hcross : -N * √η ≤ ∑ s, (overlap s).re := by
    calc
      _ = ∑ _s : Secret q n, -√η := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard, mul_neg, neg_mul]
      _ ≤ _ := sum_le_sum (fun s _ => hre s)
  let error (y : Secret q n) (x : Vec q m) : ℂ := ∑ s, dotChar (-y) s * z s x
  have hreadSum : (∑ x ∈ T, ‖(a : ℂ) * fhat f x +
      (b : ℂ) * error (A.mulVec x) x‖ ^ 2) ≤ ∑ y, success y := by
    calc
      _ = ∑ y, ∑ x ∈ T.filter (fun x => A.mulVec x = y),
          ‖(a : ℂ) * fhat f x + (b : ℂ) * error (A.mulVec x) x‖ ^ 2 :=
        (sum_fiberwise T A.mulVec _).symm
      _ ≤ _ := by
        refine sum_le_sum fun y _ => le_trans (le_of_eq ?_) (hread y)
        exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have hreindex :
      (∑ x ∈ T, (fhat f x * star (error (A.mulVec x) x)).re) =
        ∑ s, (overlap s).re := by
    have heq (x : Vec q m) : fhat f x * star (error (A.mulVec x) x) =
        ∑ s, psiHat A f s x * star (z s x) := by
      change fhat f x * star (∑ s, dotChar (-A.mulVec x) s * z s x) = _
      rw [star_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [star_mul, star_dotChar, neg_neg, psiHat_apply]
      ring
    simp_rw [heq, overlap, Complex.re_sum]
    exact sum_comm
  have henergy : a ^ 2 * (1 - η) + 2 * a * b * ∑ s, (overlap s).re ≤
      ∑ y, success y := by
    apply le_trans _ hreadSum
    have h := sum_le_sum (s := T) (fun x _ =>
      norm_sq_add_lower a b (fhat f x) (error (A.mulVec x) x))
    rwa [sum_add_distrib, ← mul_sum, ← mul_sum, hT, hreindex] at h
  rw [mul_assoc (2 : ℝ) a b, hab, ha] at henergy
  change _ ≤ (∑ y, success y) / N
  apply (le_div_iff₀ hN).2
  rw [Real.sqrt_mul (mul_nonneg hp (sub_nonneg.mpr hp₁))]
  calc
    _ = p * N * (1 - η) + 2 * √(p * (1 - p)) * (-N * √η) := by ring
    _ ≤ p * N * (1 - η) + 2 * √(p * (1 - p)) * ∑ s, (overlap s).re :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hcross (by positivity))
    _ ≤ _ := henergy

end Qatlib.Papers.QSLWEISIS25
