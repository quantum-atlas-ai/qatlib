/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PrecisionArithmetic

@[expose] public section

/-!
# The eight-interval phase decoder

[Kitaev1995], Lemma 10, uses a label in `Fin 8` at each dyadic power of the
phase. The decoder starts at the highest power. At each step the previous
label picks a lift of the half-angle, preserving half of the finer error.
The recursion operates on rational numbers.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- An estimate approximates a phase to a tolerance after an integer wrap. -/
def WrappedPhaseWithin (δ estimate phase : ℝ) : Prop :=
  ∃ m : ℤ, |estimate - phase + m| ≤ δ

/-- The center of one of the eight intervals in Lemma 10. -/
def octantCenter (s : Fin 8) : ℚ := (s.val : ℚ) / 8

/-- The source interval `[(s-1)/8,(s+1)/8]`, understood modulo integers. -/
def InSourcePhaseInterval (s : Fin 8) (φ : ℝ) : Prop :=
  ∃ m : ℤ, ((s.val : ℝ) - 1) / 8 ≤ φ + m ∧ φ + m ≤ ((s.val : ℝ) + 1) / 8

/-- Membership in a source interval is the wrapped distance bound of one
eighth from its center. -/
theorem mem_source_phase_interval_iff (s : Fin 8) (φ : ℝ) :
    InSourcePhaseInterval s φ ↔ WrappedPhaseWithin (1 / 8) (octantCenter s : ℝ) φ := by
  unfold InSourcePhaseInterval WrappedPhaseWithin
  simp only [octantCenter, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, abs_le]
  constructor
  · rintro ⟨m, h₁, h₂⟩
    refine ⟨-m, ?_, ?_⟩ <;> push_cast <;> linarith only [h₁, h₂]
  · rintro ⟨m, h₁, h₂⟩
    refine ⟨-m, ?_, ?_⟩ <;> push_cast <;> linarith only [h₁, h₂]

/-- Rounds a phase estimate to the nearest of the eight centers modulo one.
At a tie the higher adjacent center modulo one is used. -/
noncomputable def octantLabel (x : ℝ) : Fin 8 :=
  ⟨(⌊8 * x + 1 / 2⌋ % 8).toNat, by omega⟩

/-- Rounding to the eight centers adds at most one sixteenth to the wrapped
distance. -/
theorem octant_label_distance (x : ℝ) :
    WrappedPhaseWithin (1 / 16) (octantCenter (octantLabel x) : ℝ) x := by
  let n : ℤ := ⌊8 * x + 1 / 2⌋
  have hn₁ : (n : ℝ) ≤ 8 * x + 1 / 2 := Int.floor_le _
  have hn₂ : 8 * x + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hcast : ((octantLabel x).val : ℤ) + 8 * (n / 8) = n := by
    change (((n % 8).toNat : ℕ) : ℤ) + 8 * (n / 8) = n
    omega
  have hreal : ((octantLabel x).val : ℝ) + 8 * ((n / 8 : ℤ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hcast
  refine ⟨n / 8, ?_⟩
  simp only [octantCenter, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, abs_le]
  constructor <;> linarith only [hreal, hn₁, hn₂]

/-- Combining one-sixteenth phase accuracy with rounding places the true
phase in the selected interval from Lemma 10. -/
theorem octant_label_localizes {x φ : ℝ} (h : WrappedPhaseWithin (1 / 16) x φ) :
    InSourcePhaseInterval (octantLabel x) φ := by
  obtain ⟨m, hm⟩ := octant_label_distance x
  obtain ⟨n, hn⟩ := h
  apply (mem_source_phase_interval_iff _ _).2
  refine ⟨m + n, ?_⟩
  let c : ℝ := octantCenter (octantLabel x)
  change |c - φ + ((m + n : ℤ) : ℝ)| ≤ _
  rw [show c - φ + ((m + n : ℤ) : ℝ) = (c - x + m) + (x - φ + n) by push_cast; ring]
  exact (abs_add_le _ _).trans (by linarith only [hm, hn])

/-- Divides the next estimate by two after choosing the integer lift nearest
to twice the supplied center. -/
def liftDyadicEstimate (s : Fin 8) (y : ℚ) : ℚ :=
  (y + (⌊2 * octantCenter s - y + (1 / 2 : ℚ)⌋ : ℤ)) / 2

/-- A source interval selects the correct half-angle lift. A tolerance at
most one eighth at the higher scale becomes half as large. -/
theorem lift_dyadic_estimate_correct (s : Fin 8) (y : ℚ) (φ δ : ℝ)
    (hδ : δ ≤ 1 / 8) (hs : InSourcePhaseInterval s φ)
    (hy : WrappedPhaseWithin δ (y : ℝ) (2 * φ)) :
    WrappedPhaseWithin (δ / 2) (liftDyadicEstimate s y : ℝ) φ := by
  obtain ⟨m, hm⟩ := (mem_source_phase_interval_iff s φ).1 hs
  obtain ⟨t, ht⟩ := hy
  have hma := abs_le.mp hm
  have hta := abs_le.mp ht
  let c : ℝ := octantCenter s
  let n : ℤ := t - 2 * m
  have hf : ⌊2 * c - (y : ℝ) + 1 / 2⌋ = n := by
    apply Int.floor_eq_iff.mpr
    change ((t - 2 * m : ℤ) : ℝ) ≤ _ ∧ _ < ((t - 2 * m : ℤ) : ℝ) + 1
    push_cast
    constructor <;> linarith only [hma.1, hma.2, hta.1, hta.2, hδ]
  have hfr : ⌊2 * octantCenter s - y + (1 / 2 : ℚ)⌋ = n := by
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast
    exact hf
  refine ⟨m, ?_⟩
  unfold liftDyadicEstimate
  rw [hfr]
  push_cast
  rw [show ((y : ℝ) + (n : ℝ)) / 2 - φ + m = ((y : ℝ) - 2 * φ + t) / 2 by
    dsimp only [n]; push_cast; ring, abs_div]
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  exact div_le_div_of_nonneg_right ht (by norm_num)

/-- Decodes `n+1` interval labels, from highest scale to lowest. The input
index is in increasing order of the dyadic powers. -/
def decodeDyadicOctants : (n : ℕ) → (Fin (n + 1) → Fin 8) → ℚ
  | 0, s => octantCenter (s 0)
  | n + 1, s => liftDyadicEstimate (s 0) (decodeDyadicOctants n (fun j => s j.succ))

/-- When all scale labels are correct, the dyadic decoder has the error
`(1/8) / 2^n` after `n+1` levels. -/
theorem decode_dyadic_octants_correct (n : ℕ) (s : Fin (n + 1) → Fin 8) (φ : ℝ)
    (hall : ∀ j : Fin (n + 1), InSourcePhaseInterval (s j) ((2 : ℝ) ^ j.val * φ)) :
    WrappedPhaseWithin (1 / (8 * (2 : ℝ)^n)) (decodeDyadicOctants n s : ℝ) φ := by
  induction n generalizing φ with
  | zero =>
    have h := (mem_source_phase_interval_iff (s 0) φ).1 (by simpa using hall 0)
    simpa [decodeDyadicOctants] using h
  | succ n ih =>
    have htail (j : Fin (n + 1)) :
        InSourcePhaseInterval (s j.succ) ((2 : ℝ)^j.val * (2 * φ)) := by
      simpa only [Fin.val_succ, pow_succ, mul_assoc] using hall j.succ
    have hhead : InSourcePhaseInterval (s 0) φ := by simpa using hall 0
    have hδ : (1 : ℝ) / (8 * (2 : ℝ)^n) ≤ 1 / 8 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have h : (1 : ℝ) ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
      linarith
    have hh := lift_dyadic_estimate_correct _ _ φ _ hδ hhead (ih _ _ htail)
    have ht : (1 : ℝ) / (8 * (2 : ℝ) ^ n) / 2 = 1 / (8 * (2 : ℝ) ^ (n + 1)) := by
      rw [pow_succ]; ring
    simpa only [decodeDyadicOctants, ht] using hh

/-- The error after `n+1` levels is the precision `2^(-l-2)` stated in
Lemma 10, with `l = n+1`. -/
theorem decode_dyadic_octants_source_precision (n : ℕ) (s : Fin (n + 1) → Fin 8) (φ : ℝ)
    (hall : ∀ j : Fin (n + 1), InSourcePhaseInterval (s j) ((2 : ℝ) ^ j.val * φ)) :
    WrappedPhaseWithin ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ) - 2))
      (decodeDyadicOctants n s : ℝ) φ := by
  have hexp : -((n + 1 : ℕ) : ℤ) - 2 = -((n + 3 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, pow_add]
  have hs : ((2 : ℝ)^n * (2 : ℝ)^3)⁻¹ = 1 / (8 * (2 : ℝ)^n) := by
    norm_num
    rw [mul_comm, one_div]
  rw [hs]
  exact decode_dyadic_octants_correct n s φ hall

/-- The rational decoder is on the source dyadic grid of denominator
`8 * 2^n` after `n+1` levels. -/
theorem decode_dyadic_octants_grid (n : ℕ) (s : Fin (n + 1) → Fin 8) :
    ∃ m : ℤ, decodeDyadicOctants n s = (m : ℚ) / (8 * (2 : ℚ)^n) := by
  induction n with
  | zero =>
    refine ⟨(s 0).val, ?_⟩
    simp [decodeDyadicOctants, octantCenter]
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (fun j => s j.succ)
    let y := decodeDyadicOctants n (fun j => s j.succ)
    let a : ℤ := ⌊2 * octantCenter (s 0) - y + (1 / 2 : ℚ)⌋
    refine ⟨m + 8 * (2 : ℤ)^n * a, ?_⟩
    change (y + (a : ℚ)) / 2 = _
    rw [show y = (m : ℚ) / (8 * (2 : ℚ)^n) from hm, pow_succ]
    push_cast
    field_simp

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
