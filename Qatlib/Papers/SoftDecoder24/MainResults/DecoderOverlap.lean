/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SoftDecoder24.MainResults.Characters.SourceCharacters
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average overlap of phase-modulated code states

This formalizes the periodic-state argument of [ChaillouxTillich2024], Proposition 6,
Lemmas 1 and 2, and Proposition 7 ([arXiv v2](https://arxiv.org/abs/2411.12553v2)).
The amplitudes use `Qatlib.Papers.SoftDecoder24.MainResults.Basic.periodicAmp`.
For errors selected at most once per code coset, the proof gives the lower bound by
the accepted error mass used in the proof of Theorem 6, before the Fourier transform.
The character model is over `ZMod q`. It agrees with the paper's field model for prime `q`.
The results concern state amplitudes and leave the decoder circuit and its cost open.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Finset
open Qatlib.Papers.SoftDecoder24.MainResults.Basic
open Qatlib.Papers.SoftDecoder24.MainResults.Characters

namespace Qatlib.Papers.SoftDecoder24.MainResults.DecoderOverlap

/-- The complex Euclidean inner product of amplitude vectors, conjugate-linear in the first slot. -/
def overlap {X : Type*} [Fintype X] (F G : X → ℂ) : ℂ := ∑ x, star (F x) * G x

/-- The periodic state divided by its Euclidean norm. A zero-norm state gives the zero vector. -/
def normalizedPeriodic {q n : ℕ} [NeZero q] (C : Submodule (ZMod q) (Fin n → ZMod q))
    (F : (Fin n → ZMod q) → ℂ) (v x : Fin n → ZMod q) : ℂ :=
  ((Real.sqrt (Zv C F v) : ℝ) : ℂ)⁻¹ * periodicAmp C F v x

/-- Conjugate multiplication gives the squared coordinate modulus. -/
private theorem star_mul_self_eq (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

/-- A diagonal Euclidean overlap is the real sum of squared coordinate moduli. -/
private theorem overlap_self {X : Type*} [Fintype X] (F : X → ℂ) :
    overlap F F = ((∑ x, ‖F x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [overlap, Complex.ofReal_sum, star_mul_self_eq]

variable {q n : ℕ} [NeZero q]

local notation "Word" => (Fin n → ZMod q)

/-- Expand a coordinate of the periodic overlap into its two codeword indices. -/
private theorem expand_coordinate (C : Submodule (ZMod q) Word) (F G : Word → ℂ)
    (v x : Word) :
    star (periodicAmp C F v x) * periodicAmp C G v x =
      ∑ c ∈ codeSum C, ∑ d ∈ codeSum C,
        (star (vchar c v) * vchar d v) * (star (F (x - c)) * G (x - d)) := by
  classical
  simp only [periodicAmp, star_sum, star_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

/-- Translating the coordinates by a fixed word preserves the sum of their overlaps. -/
private theorem sum_translate (f : Word → ℂ) (c : Word) :
    (∑ x, f (x - c)) = ∑ x, f x := by
  exact Equiv.sum_comp (Equiv.subRight c) f

/-- The sum over phase labels of the mixed periodic overlap retains exactly the diagonal
codeword terms. This is the complex mean identity underlying Lemma 2. -/
theorem sum_periodic_overlap (C : Submodule (ZMod q) Word) (F G : Word → ℂ) :
    (∑ v, overlap (periodicAmp C F v) (periodicAmp C G v)) =
      (Fintype.card Word : ℂ) * (codeSum C).card * overlap F G := by
  classical
  have hchar (c d : Word) :
      (∑ v, star (vchar c v) * vchar d v) =
        if d = c then (Fintype.card Word : ℂ) else 0 := by
    calc
      _ = ∑ v, vchar v d * star (vchar v c) := sum_congr rfl fun v _ => by
        rw [mul_comm, source_proposition2_symm v c, source_proposition2_symm v d]
      _ = _ := by
        rw [sum_vchar_mul_star]
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  unfold overlap
  simp only [expand_coordinate]
  rw [sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
    enter [2, c]
    rw [sum_comm]
    enter [2, d]
    rw [← sum_mul, hchar]
  have hcollapse (x : Word) (c : Word) (hc : c ∈ codeSum C) :
      (∑ d ∈ codeSum C, (if d = c then (Fintype.card Word : ℂ) else 0) *
        (star (F (x - c)) * G (x - d))) =
        (Fintype.card Word : ℂ) * (star (F (x - c)) * G (x - c)) := by
    simp [ite_mul, hc]
  calc
    _ = ∑ x, ∑ c ∈ codeSum C, (Fintype.card Word : ℂ) *
        (star (F (x - c)) * G (x - c)) :=
      sum_congr rfl fun x _ => sum_congr rfl fun c hc => hcollapse x c hc
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, sum_translate (fun x => star (F x) * G x), sum_const,
        nsmul_eq_mul]
      ring

/-- The uniform mean of squared Euclidean norms of the periodic states is the code size
times the input squared norm, as in Lemma 1. -/
theorem mean_periodic_mass (C : Submodule (ZMod q) Word) (F : Word → ℂ) :
    (∑ v, Zv C F v) / Fintype.card Word = (codeSum C).card * ∑ x, ‖F x‖ ^ 2 := by
  have h := sum_periodic_overlap C F F
  simp only [overlap_self, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_inj] at h
  have hcard : (0 : ℝ) < Fintype.card Word := by exact_mod_cast Fintype.card_pos
  apply (div_eq_iff (ne_of_gt hcard)).2
  unfold Zv
  rw [h]
  ring

/-- Lemma 2. The mean modulus of the raw periodic overlap divided by the code size
dominates the modulus of the input overlap. -/
theorem mean_periodic_overlap_norm_ge (C : Submodule (ZMod q) Word) (F G : Word → ℂ) :
    ‖overlap F G‖ ≤
      (∑ v, ‖overlap (periodicAmp C F v) (periodicAmp C G v)‖) /
        ((Fintype.card Word : ℝ) * (codeSum C).card) := by
  classical
  have hc : 0 < ((codeSum C).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨0, by simp [codeSum]⟩
  have hv : 0 < (Fintype.card Word : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ (mul_pos hv hc)).2
  have h := norm_sum_le univ (fun v => overlap (periodicAmp C F v) (periodicAmp C G v))
  simpa only [sum_periodic_overlap, norm_mul, Complex.norm_natCast, mul_comm ‖overlap F G‖]
    using h

/-- Multiplying the normalized periodic state by its original Euclidean norm recovers the
original amplitudes, including at phase labels of zero mass. -/
private theorem restore_periodic (C : Submodule (ZMod q) Word) (F : Word → ℂ) (v x : Word) :
    periodicAmp C F v x = (Real.sqrt (Zv C F v) : ℂ) * normalizedPeriodic C F v x := by
  by_cases h : Zv C F v = 0
  · have hxle : ‖periodicAmp C F v x‖ ^ 2 ≤ Zv C F v :=
      single_le_sum (f := fun y => ‖periodicAmp C F v y‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ x)
    rw [h] at hxle
    have hx : ‖periodicAmp C F v x‖ ^ 2 = 0 := le_antisymm hxle (sq_nonneg _)
    have hz : periodicAmp C F v x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    simp [h, hz, normalizedPeriodic]
  · have hs : (Real.sqrt (Zv C F v) : ℂ) ≠ 0 := by
      simp only [Complex.ofReal_ne_zero, ne_eq, Real.sqrt_eq_zero']
      exact not_le.mpr (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h))
    rw [normalizedPeriodic, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- Proposition 6 with arbitrary input mass for `G`. If every periodic `G` state has squared
norm `b > 0`, the uniform mean of normalized squared overlaps is at least the input squared
overlap times the code size divided by `b`. In the paper, `b` is the code size. -/
theorem mean_normalized_overlap_ge (C : Submodule (ZMod q) Word) (F G : Word → ℂ)
    (hF : ∑ x, ‖F x‖ ^ 2 = 1) (b : ℝ) (hb : 0 < b) (hG : ∀ v, Zv C G v = b) :
    (codeSum C).card * ‖overlap F G‖ ^ 2 / b ≤
      (∑ v, ‖overlap (normalizedPeriodic C F v) (normalizedPeriodic C G v)‖ ^ 2) /
        Fintype.card Word := by
  let a (v : Word) := Real.sqrt (Zv C F v)
  let o (v : Word) := ‖overlap (normalizedPeriodic C F v) (normalizedPeriodic C G v)‖
  have hpoint (v : Word) :
      ‖overlap (periodicAmp C F v) (periodicAmp C G v)‖ = Real.sqrt b * (a v * o v) := by
    have heq : overlap (periodicAmp C F v) (periodicAmp C G v) =
        (Real.sqrt b : ℂ) * (a v : ℂ) *
          overlap (normalizedPeriodic C F v) (normalizedPeriodic C G v) := by
      unfold overlap
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [restore_periodic C F v x, restore_periodic C G v x, hG]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      unfold a
      ring
    rw [heq]
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), o, a, mul_assoc]
  have hcount : 0 < (Fintype.card Word : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcode : 0 < ((codeSum C).card : ℝ) := by
    classical
    exact_mod_cast card_pos.mpr ⟨0, by simp [codeSum]⟩
  have hsum := norm_sum_le univ (fun v => overlap (periodicAmp C F v) (periodicAmp C G v))
  rw [sum_periodic_overlap] at hsum
  simp only [hpoint, ← mul_sum, norm_mul, Complex.norm_natCast] at hsum
  have hsquares : (∑ v, a v ^ 2) = (Fintype.card Word : ℝ) * (codeSum C).card := by
    have hnonneg (v : Word) : 0 ≤ Zv C F v := sum_nonneg fun _ _ => sq_nonneg _
    simp only [a, Real.sq_sqrt (hnonneg _)]
    have hm := mean_periodic_mass C F
    rw [hF, mul_one, div_eq_iff (ne_of_gt hcount)] at hm
    simpa only [mul_comm] using hm
  have hcs := sum_mul_sq_le_sq_mul_sq univ a o
  rw [hsquares] at hcs
  have hs := pow_le_pow_left₀ (by positivity) hsum 2
  simp only [mul_pow, Real.sq_sqrt hb.le] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_left hcs hb.le)
  apply (div_le_div_iff₀ hb hcount).2
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Word : ℝ) * (codeSum C).card by positivity)
  convert h using 1 <;> ring

/-- If the support of `G` meets each code coset at most once, the periodic state has the
same squared Euclidean norm at every phase label. This is the support form of Proposition 7. -/
theorem periodic_mass_of_coset_injective (C : Submodule (ZMod q) Word) (G : Word → ℂ)
    (hG : ∀ e e', G e ≠ 0 → G e' ≠ 0 → e - e' ∈ C → e = e') (v : Word) :
    Zv C G v = (codeSum C).card * ∑ e, ‖G e‖ ^ 2 := by
  classical
  have hdiag (c : Word) : star (vchar c v) * vchar c v = 1 := by
    rw [mul_comm, vchar_mul_star]
    simp [char]
  have hx (x : Word) : star (periodicAmp C G v x) * periodicAmp C G v x =
      ∑ c ∈ codeSum C, star (G (x - c)) * G (x - c) := by
    rw [expand_coordinate]
    refine sum_congr rfl fun c hc => ?_
    rw [sum_eq_single_of_mem c hc, hdiag, one_mul]
    intro d hd hdc
    by_cases hzc : G (x - c) = 0
    · simp [hzc]
    by_cases hzd : G (x - d) = 0
    · simp [hzd]
    exfalso
    have hmem : (x - c) - (x - d) ∈ C := by
      rw [show (x - c) - (x - d) = d - c by abel]
      exact C.sub_mem (by simpa [codeSum] using hd) (by simpa [codeSum] using hc)
    exact hdc (sub_right_inj.mp (hG _ _ hzc hzd hmem)).symm
  have H : overlap (periodicAmp C G v) (periodicAmp C G v) =
      (codeSum C).card * overlap G G := by
    unfold overlap
    simp only [hx]
    rw [sum_comm]
    calc
      _ = ∑ _c ∈ codeSum C, ∑ e, star (G e) * G e :=
        sum_congr rfl fun c _ => sum_translate (fun e => star (G e) * G e) c
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  simpa only [Zv, overlap_self, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_inj] using H

/-- The accepted error mass is a lower bound on the uniform mean squared overlap with the
ideal normalized periodic state. The accepted errors meet each code coset at most once, and
their mass is positive. This is the pre-Fourier fidelity bound in the proof of Theorem 6. -/
theorem mean_accepted_overlap_ge (C : Submodule (ZMod q) Word) (F : Word → ℂ)
    (hF : ∑ e, ‖F e‖ ^ 2 = 1) (D : Finset Word)
    (hD : ∀ e ∈ D, ∀ e' ∈ D, e - e' ∈ C → e = e')
    (hP : 0 < ∑ e ∈ D, ‖F e‖ ^ 2) :
    (∑ e ∈ D, ‖F e‖ ^ 2) ≤
      (∑ v, ‖overlap (normalizedPeriodic C F v)
        (normalizedPeriodic C (fun e => if e ∈ D then F e else 0) v)‖ ^ 2) /
        Fintype.card Word := by
  classical
  let G (e : Word) := if e ∈ D then F e else 0
  let P := ∑ e ∈ D, ‖F e‖ ^ 2
  have hmass : ∑ e, ‖G e‖ ^ 2 = P := by
    simp [G, P, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
  have hover : overlap F G = (P : ℂ) := by
    simp only [overlap, G, P, mul_ite, mul_zero, Complex.ofReal_sum, star_mul_self_eq]
    simp
  have hG (v : Word) : Zv C G v = (codeSum C).card * P := by
    rw [periodic_mass_of_coset_injective C G ?_ v, hmass]
    intro e e' he he' hdiff
    exact hD e (by by_contra h; simp [G, h] at he) e'
      (by by_contra h; simp [G, h] at he') hdiff
  have hc : 0 < ((codeSum C).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨0, by simp [codeSum]⟩
  change 0 < P at hP
  have h := mean_normalized_overlap_ge C F G hF _ (mul_pos hc hP) hG
  rw [hover, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP] at h
  have heq : (codeSum C).card * P ^ 2 / ((codeSum C).card * P) = P :=
    (div_eq_iff (mul_ne_zero hc.ne' hP.ne')).2 (by ring)
  rwa [heq] at h

end Qatlib.Papers.SoftDecoder24.MainResults.DecoderOverlap
