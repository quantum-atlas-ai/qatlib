/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CarlemanSim26.MainResults.Core.CarlemanObjects
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform separation of Carleman eigenvalue sums

For the finite complex spectra in [CarlemanSim26], Section 5.4
([arXiv v2](https://arxiv.org/abs/2509.07155v2)),
the Poincaré condition and ordinary nonresonance give a single positive gap after
normalizing by the excess degree. The converse uses integer rounding of a convex
combination. The split-spectrum and frequency-shift results supply the gaps used
in the autonomous and oscillatory truncation arguments.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.CarlemanSim26.MainResults

/-- Finitely many positive real numbers have a common positive lower bound. -/
private theorem finite_positive_lower_bound {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, c ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc, hle⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min (f a) c, lt_min (hf a (Finset.mem_insert_self a s)) hc, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle _ hi)

/-- On a nonempty compact simplex whose spectral barycenters avoid zero,
the Euclidean norm of those barycenters has a positive lower bound. -/
private theorem convex_norm_lower_bound {ι : Type} [Fintype ι] [Nonempty ι]
    (lam : ι → ℂ)
    (h : ∀ w : ι → ℝ, (∑ j, w j) = 1 → (∀ j, 0 ≤ w j) →
      (∑ j, (w j : ℂ) * lam j) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ι → ℝ, (∑ j, w j) = 1 → (∀ j, 0 ≤ w j) →
      c ≤ ‖∑ j, (w j : ℂ) * lam j‖ := by
  classical
  let S : Set (ι → ℝ) := {w | (∀ j, w j ∈ Set.Icc 0 1) ∧ (∑ j, w j) = 1}
  have hS : S = Set.Icc (0 : ι → ℝ) 1 ∩ {w | (∑ j, w j) = 1} := by
    ext w
    change ((∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ _) ↔ (((∀ j, 0 ≤ w j) ∧
      (∀ j, w j ≤ 1)) ∧ _)
    exact and_congr forall_and Iff.rfl
  have hc : IsCompact S := by
    rw [hS]
    exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hn : S.Nonempty := ⟨fun j => if j = i then 1 else 0, by
    constructor
    · intro j
      by_cases hj : j = i <;> simp [hj]
    · simp⟩
  obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn (f := fun w => ‖∑ j, (w j : ℂ) * lam j‖)
    hn (by fun_prop)
  refine ⟨_, norm_pos_iff.mpr (h w hw.2 fun j => (hw.1 j).1), ?_⟩
  intro v hv hs
  exact hmin ⟨fun j => ⟨hs j, hv ▸ Finset.single_le_sum (fun k _ => hs k) (Finset.mem_univ j)⟩, hv⟩

/-- A lower bound on the norm of convex combinations controls high degrees.
Nonresonance controls the finitely many remaining coefficient vectors. -/
private theorem uniform_gap_of_convex_separation {ι : Type} [Fintype ι]
    (lam : ι → ℂ)
    (hn : ∀ i (a : ι → ℕ), 2 ≤ ∑ j, a j → lam i ≠ ∑ j, (a j : ℂ) * lam j)
    (hp : ∀ w : ι → ℝ, (∑ j, w j) = 1 → (∀ j, 0 ≤ w j) →
      (∑ j, (w j : ℂ) * lam j) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i (a : ι → ℕ), 2 ≤ ∑ j, a j →
      δ * (((∑ j, a j : ℕ) : ℝ) - 1) ≤ ‖lam i - ∑ j, (a j : ℂ) * lam j‖ := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨1, by norm_num, fun i => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨c, hc, hconv⟩ := convex_norm_lower_bound lam hp
    let B := ∑ j, ‖lam j‖
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * B / c)
    have hK' : 2 * B < (K : ℝ) * c := (div_lt_iff₀ hc).mp hK
    let s := (Finset.univ : Finset (ι × (ι → Fin K))).filter
      (fun p => 2 ≤ ∑ j, (p.2 j).val)
    let ratio (p : ι × (ι → Fin K)) :=
      ‖lam p.1 - ∑ j, ((p.2 j).val : ℂ) * lam j‖ / (((∑ j, (p.2 j).val : ℕ) : ℝ) - 1)
    obtain ⟨d, hd, hsmall⟩ := finite_positive_lower_bound s ratio (by
      intro p hmem
      have hp₂ := (Finset.mem_filter.mp hmem).2
      have hpℝ : (2 : ℝ) ≤ ((∑ j, (p.2 j).val : ℕ) : ℝ) := by exact_mod_cast hp₂
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hn _ _ hp₂))) (by linarith))
    refine ⟨min (c / 2) d, lt_min (by positivity) hd, ?_⟩
    intro i a ha
    let m : ℕ := ∑ j, a j
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast ha
    have hden : 0 < (m : ℝ) - 1 := by linarith
    have hterm (j : ι) : a j ≤ m :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (a k)) (Finset.mem_univ j)
    by_cases hlarge : K ≤ m
    · let w (j : ι) : ℝ := a j / (m : ℝ)
      have hmpos : 0 < (m : ℝ) := by linarith
      have hw : ∑ j, w j = 1 := by
        simp only [w, ← Finset.sum_div, ← Nat.cast_sum]
        exact div_self hmpos.ne'
      have hscaled : ∑ j, (a j : ℂ) * lam j = (m : ℂ) * ∑ j, (w j : ℂ) * lam j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
        simp only [w, Complex.ofReal_div, Complex.ofReal_natCast]
        field_simp
      have hnorm := mul_le_mul_of_nonneg_left (hconv w hw fun j => by positivity) hmpos.le
      have hbound : (m : ℝ) * c ≤ ‖∑ j, (a j : ℂ) * lam j‖ := by
        simpa only [hscaled, norm_mul, Complex.norm_natCast] using hnorm
      have htri := norm_sub_norm_le (∑ j, (a j : ℂ) * lam j) (lam i)
      rw [norm_sub_rev] at htri
      have hi : ‖lam i‖ ≤ B := Finset.single_le_sum (fun j _ => norm_nonneg (lam j)) (Finset.mem_univ i)
      have hKm : (K : ℝ) ≤ m := by exact_mod_cast hlarge
      have hmc := mul_le_mul_of_nonneg_right hKm hc.le
      calc
        _ ≤ (c / 2) * ((m : ℝ) - 1) := mul_le_mul_of_nonneg_right (min_le_left _ _) hden.le
        _ ≤ ‖lam i - ∑ j, (a j : ℂ) * lam j‖ := by nlinarith
    · let p : ι × (ι → Fin K) := ⟨i, fun j => ⟨a j, (hterm j).trans_lt (lt_of_not_ge hlarge)⟩⟩
      have hle : d ≤ ratio p := hsmall p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le |>.trans
        ((le_div_iff₀ hden).mp hle)

/-- A positive normalized gap excludes convex combinations through zero: rounding
the scaled weights changes the eigenvalue sum by a bounded amount at any degree. -/
private theorem convex_separation_of_uniform_gap {n : ℕ} {lam : Fin n → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hgap : IsDeltaNonresonant lam δ) : InPoincareDomain lam := by
  classical
  intro w hw hs hz
  have hne : Nonempty (Fin n) := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl _ => simp at hw
    | inr he => exact he
  obtain ⟨i⟩ := hne
  let B : ℝ := ‖lam i‖ + ∑ j, ‖lam j‖
  have hB : 0 ≤ B := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((n : ℝ) + 2 + B / δ)
  let a (j : Fin n) := ⌊(K : ℝ) * w j⌋₊
  have ha (j : Fin n) : (K : ℝ) * w j ≤ (a j : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hmass : (K : ℝ) ≤ ((∑ j, a j : ℕ) : ℝ) + n := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha j)
    simpa only [← Finset.mul_sum, hw, mul_one, Finset.sum_add_distrib,
      ← Nat.cast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hsum
  have hBδ : 0 ≤ B / δ := div_nonneg hB hδ.le
  have hdegR : (2 : ℝ) ≤ ((∑ j, a j : ℕ) : ℝ) := by linarith
  have hdeg : 2 ≤ ∑ j, a j := by exact_mod_cast hdegR
  let e (j : Fin n) : ℝ := (a j : ℝ) - (K : ℝ) * w j
  have he (j : Fin n) : |e j| ≤ 1 :=
    Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg K) (hs j))
  have herr : (∑ j, (a j : ℂ) * lam j) = ∑ j, (e j : ℂ) * lam j := by
    simp only [e, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hz, mul_zero, sub_zero]
  have hnorm : ‖lam i - ∑ j, (a j : ℂ) * lam j‖ ≤ B := by
    rw [herr]
    refine (norm_sub_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
    exact Finset.sum_le_sum fun j _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right (he j) (norm_nonneg (lam j))
  have hbig : B / δ < ((∑ j, a j : ℕ) : ℝ) - 1 := by linarith
  have hlt := (div_lt_iff₀ hδ).mp hbig
  nlinarith [hgap i a hdeg]

/-- A uniform positive normalized gap exists exactly when the spectrum is
nonresonant and its convex hull avoids the origin, as in Lemma 5.6. -/
public theorem exists_delta_nonresonant_iff {n : ℕ} (lam : Fin n → ℂ) :
    (∃ δ : ℝ, 0 < δ ∧ IsDeltaNonresonant lam δ) ↔
      IsNonresonant lam ∧ InPoincareDomain lam := by
  constructor
  · rintro ⟨δ, hδ, hg⟩
    refine ⟨?_, convex_separation_of_uniform_gap hδ hg⟩
    intro i a ha he
    have hm : (2 : ℝ) ≤ ((∑ j, a j : ℕ) : ℝ) := by exact_mod_cast ha
    have hpos : 0 < δ * (((∑ j, a j : ℕ) : ℝ) - 1) := mul_pos hδ (by linarith)
    have hle : δ * (((∑ j, a j : ℕ) : ℝ) - 1) ≤ 0 := by simpa [he] using hg i a ha
    exact hpos.not_ge hle
  · rintro ⟨hn, hp⟩
    exact uniform_gap_of_convex_separation lam hn hp

/-- Restricting to eigenvalues in the closed left half-plane with strictly
positive imaginary part on its boundary places zero outside their convex hull. -/
private theorem convex_separation_of_left_upper_spectrum {ι : Type} [Fintype ι]
    (lam : ι → ℂ) (hre : ∀ j, (lam j).re ≤ 0)
    (hside : ∀ j, (lam j).re < 0 ∨ 0 < (lam j).im)
    (w : ι → ℝ) (hw : ∑ j, w j = 1) (hn : ∀ j, 0 ≤ w j) :
    (∑ j, (w j : ℂ) * lam j) ≠ 0 := by
  classical
  intro hz
  have hreal : ∑ j, w j * (lam j).re = 0 := by
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re hz
  have himag : ∑ j, w j * (lam j).im = 0 := by
    simpa [Complex.im_sum, Complex.mul_im] using congrArg Complex.im hz
  have hboundary (j : ι) (hj : 0 < w j) : (lam j).re = 0 := by
    have hle : -(w j * (lam j).re) ≤ ∑ k, -(w k * (lam k).re) :=
      Finset.single_le_sum (fun k _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hn k) (hre k)))
        (Finset.mem_univ j)
    rw [Finset.sum_neg_distrib, hreal, neg_zero] at hle
    exact le_antisymm (hre j) (nonneg_of_mul_nonneg_right (neg_nonpos.mp hle) hj)
  have hnonneg (j : ι) : 0 ≤ w j * (lam j).im := by
    by_cases hj : 0 < w j
    · have him := (hside j).resolve_left (by rw [hboundary j hj]; exact lt_irrefl _)
      exact (mul_pos hj him).le
    · simp [le_antisymm (le_of_not_gt hj) (hn j)]
  have hex : ∃ j, 0 < w j := by
    by_contra! hall
    simp [fun j => le_antisymm (hall j) (hn j)] at hw
  obtain ⟨j, hj⟩ := hex
  have him := (hside j).resolve_left (by rw [hboundary j hj]; exact lt_irrefl _)
  exact (mul_pos hj him).not_ge (himag ▸ Finset.single_le_sum (fun k _ => hnonneg k)
    (Finset.mem_univ j))

/-- The upper and lower spectral sets of Assumption 5.10 admit a common
degree-normalized gap for a nonresonant spectrum in the closed left half-plane.
This is the spectral conclusion of Lemma 5.11. -/
public theorem exists_common_delta_nonresonant {n : ℕ} (lam : Fin n → ℂ)
    (upper lower : Finset (Fin n)) (hn : IsNonresonant lam) (hre : ∀ j, (lam j).re ≤ 0)
    (hupper : ∀ j ∈ upper, (lam j).re < 0 ∨ 0 < (lam j).im)
    (hlower : ∀ j ∈ lower, (lam j).re < 0 ∨ (lam j).im < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ ({upper, lower} : Finset (Finset (Fin n))),
      ∀ (i : S) (a : S → ℕ), 2 ≤ ∑ j, a j →
        δ * (((∑ j, a j : ℕ) : ℝ) - 1) ≤ ‖lam i - ∑ j, (a j : ℂ) * lam j‖ := by
  classical
  have restrict (S : Finset (Fin n)) (i : S) (a : S → ℕ) (ha : 2 ≤ ∑ j, a j) :
      lam i ≠ ∑ j, (a j : ℂ) * lam j := by
    let b (j : Fin n) : ℕ := if h : j ∈ S then a ⟨j, h⟩ else 0
    have hsum (R : Type) [AddCommMonoid R] (f : Fin n → ℕ → R) (hf : ∀ j, f j 0 = 0) :
        ∑ j, f j (b j) = ∑ j : S, f j (a j) := by
      have hzero : ∑ j ∈ (Finset.univ.filter fun j => j ∉ S), f j (b j) = 0 := by
        exact Finset.sum_eq_zero fun j hj => by simp [b, (Finset.mem_filter.mp hj).2, hf]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S)]
      rw [hzero, add_zero]
      apply Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : S))
      · simp
      · intro j _ k _ he
        exact congrArg Subtype.val he
      · intro j _
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩, rfl⟩
      · intro j hj
        simp [b, (Finset.mem_filter.mp hj).2]
    have hmass := hsum ℕ (fun _ k => k) (fun _ => rfl)
    have hval := hsum ℂ (fun j k => (k : ℂ) * lam j) (by simp)
    exact hval ▸ hn i b (hmass.symm ▸ ha)
  obtain ⟨dp, hdp, hp⟩ := uniform_gap_of_convex_separation (fun j : upper => lam j)
    (restrict upper) (convex_separation_of_left_upper_spectrum _ (fun j => hre j)
      (fun j => hupper j j.property))
  have hconv (w : lower → ℝ) (hw : ∑ j, w j = 1) (hnw : ∀ j, 0 ≤ w j) :
      (∑ j, (w j : ℂ) * lam j) ≠ 0 := by
    intro hz
    refine convex_separation_of_left_upper_spectrum (fun j : lower => star (lam j))
      (fun j => by simpa using hre j) (fun j => by
        simpa [neg_pos] using hlower j j.property) w hw hnw ?_
    simpa only [Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, map_zero] using
      congrArg (starRingEnd ℂ) hz
  obtain ⟨dm, hdm, hm⟩ := uniform_gap_of_convex_separation (fun j : lower => lam j)
    (restrict lower) hconv
  refine ⟨min dp dm, lt_min hdp hdm, ?_⟩
  intro S hS i a ha
  have ha' : (2 : ℝ) ≤ ((∑ j, a j : ℕ) : ℝ) := by exact_mod_cast ha
  have hden : 0 ≤ ((∑ j, a j : ℕ) : ℝ) - 1 := by linarith
  rcases Finset.mem_insert.mp hS with rfl | he
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hden).trans (hp i a ha)
  · have hEq := Finset.mem_singleton.mp he
    subst S
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hden).trans (hm i a ha)

/-- The imaginary shift used in Theorem 5.13 gives the explicit gap `ω/4`
simultaneously at every degree, even when the unshifted spectrum is resonant. -/
public theorem delta_nonresonant_imaginary_shift {n : ℕ} {lam : Fin n → ℂ} {ω : ℝ}
    (hω : 0 < ω) (hband : ∀ j, |(lam j).im| ≤ ω / 4) :
    IsDeltaNonresonant (fun j => lam j + (ω : ℂ) * Complex.I) (ω / 4) := by
  intro i a ha
  let μ (j : Fin n) := lam j + (ω : ℂ) * Complex.I
  have hμ (j : Fin n) : 3 * ω / 4 ≤ (μ j).im ∧ (μ j).im ≤ 5 * ω / 4 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hband j)
    simp [μ, Complex.add_im, Complex.mul_im]
    constructor <;> linarith
  have hsum : ((∑ j, a j : ℕ) : ℝ) * (3 * ω / 4) ≤
      (∑ j, (a j : ℂ) * μ j).im := by
    rw [Nat.cast_sum, Finset.sum_mul, Complex.im_sum]
    exact Finset.sum_le_sum fun j _ => by
      simpa [Complex.mul_im] using mul_le_mul_of_nonneg_left (hμ j).1 (Nat.cast_nonneg (a j))
  have hm : (2 : ℝ) ≤ ((∑ j, a j : ℕ) : ℝ) := by exact_mod_cast ha
  change _ ≤ ‖μ i - ∑ j, (a j : ℂ) * μ j‖
  have hnorm := Complex.im_le_norm ((∑ j, (a j : ℂ) * μ j) - μ i)
  rw [Complex.sub_im, norm_sub_rev] at hnorm
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) hω.le, (hμ i).2]

end Qatlib.Papers.CarlemanSim26.MainResults
