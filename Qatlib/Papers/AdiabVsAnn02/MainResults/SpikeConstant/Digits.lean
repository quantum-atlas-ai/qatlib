/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Limit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Reported decimal precision of the gap and minimizing location

At unit field the exact limiting coefficient lies between 1.3489025
and 1.3489029. This proves both decimal predictions in the large-size
sentence surrounding Eq. (33), separately from any finite-size fit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open QuantumSpike Real Set Filter
open scoped Topology

private theorem two : (1.4142135:ℝ) ≤ √2 ∧ √2 ≤ 1.4142136 := by
  exact ⟨le_sqrt_of_sq_le (by norm_num),(sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)⟩

private theorem three : (1.7320508:ℝ) ≤ √3 ∧ √3 ≤ 1.7320509 := by
  exact ⟨le_sqrt_of_sq_le (by norm_num),(sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)⟩

private theorem circle : (1.7724538:ℝ) ≤ √π ∧ √π ≤ 1.7724539 := by
  exact ⟨le_sqrt_of_sq_le (by linarith only [Real.pi_gt_d20]),
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [Real.pi_lt_d20]⟩⟩

/-- Certified decimal enclosure of the exact limiting prefactor. -/
theorem digits : coefficient 1 ∈ Ioo (1.3489025:ℝ) 1.3489029 := by
  obtain ⟨h₂,k₂⟩ := two
  obtain ⟨h₃,k₃⟩ := three
  obtain ⟨hπ,kπ⟩ := circle
  rw [coefficient,resonance,central,← mul_div_assoc (8:ℝ) 1 (1+√3),mul_one]
  constructor
  · calc
      (1.3489025:ℝ) < (8:ℝ)/(1+1.7320509) * (1.4142135/(1.7320509*1.7724539)) := by norm_num
      _ ≤ (8:ℝ)/(1+√3) * (√2/(√3*√π)) := by gcongr
  · calc
      (8:ℝ)/(1+√3) * (√2/(√3*√π)) ≤ (8:ℝ)/(1+1.7320508) * (1.4142136/(1.7320508*1.7724538)) := by gcongr
      _ < (1.3489029:ℝ) := by norm_num

/-- Every sufficiently large minimum gap has the reported two-place
normalization, and the chosen minimizing point has the printed three
decimal places along any sequence of exact minima at unit field. -/
theorem reported {u : ℕ → ℝ} (h : Minimizes 1 u) :
    ∀ᶠ m : ℕ in atTop,
      ⌊100 * (√((4*m:ℕ):ℝ) * minimumGap (4*m) 1) + 1/2⌋₊ = 135 ∧
      ⌊1000 * u m + 1/2⌋₊ = 366 := by
  have hg := (minimum_limit zero_lt_one).eventually (Ioo_mem_nhds digits.1 digits.2)
  have hs := (h.location zero_lt_one).eventually (Ioo_mem_nhds unit_rounding.1 unit_rounding.2)
  filter_upwards [hg,hs] with m hm ht
  obtain ⟨hl,hu⟩ := hm
  obtain ⟨ha,hb⟩ := ht
  constructor
  · apply (Nat.floor_eq_iff (by linarith only [hl])).mpr
    norm_num at hl hu ⊢
    constructor <;> linarith only [hl,hu]
  · apply (Nat.floor_eq_iff (by linarith only [ha])).mpr
    norm_num
    constructor <;> linarith only [ha,hb]

/-- The eventual decimal assertions hold uniformly over all minimizers
at each sufficiently large size, including in the case of ties. -/
theorem uniform_digits :
    ∀ᶠ m : ℕ in atTop,
      ⌊100 * (√((4*m:ℕ):ℝ) * minimumGap (4*m) 1) + 1/2⌋₊ = 135 ∧
      ∀ s ∈ Icc (0:ℝ) 1, spikeFieldGap (4*m) 1 s = minimumGap (4*m) 1 →
        ⌊1000*s+1/2⌋₊ = 366 := by
  let bad (m : ℕ) := ∃ s ∈ Icc (0:ℝ) 1, spikeFieldGap (4*m) 1 s = minimumGap (4*m) 1 ∧
      ⌊1000*s+1/2⌋₊ ≠ 366
  have choice (m : ℕ) : ∃ s : ℝ,
      (s ∈ Icc (0:ℝ) 1 ∧ spikeFieldGap (4*m) 1 s = minimumGap (4*m) 1) ∧
      (bad m → ⌊1000*s+1/2⌋₊ ≠ 366) := by
    by_cases hm : bad m
    · obtain ⟨s,hs,he,hw⟩ := hm
      exact ⟨s,⟨hs,he⟩,fun _ => hw⟩
    · obtain ⟨s,hs,he⟩ := Tunneling.spike_attains (4*m) 1
      exact ⟨s,⟨hs,he⟩,fun h => False.elim (hm h)⟩
  choose u hu using choice
  have h : Minimizes 1 u := fun m => (hu m).1
  filter_upwards [reported h] with m hm
  refine ⟨hm.1,fun s hs he => ?_⟩
  by_contra hh
  exact (hu m).2 ⟨s,hs,he,hh⟩ hm.2

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
