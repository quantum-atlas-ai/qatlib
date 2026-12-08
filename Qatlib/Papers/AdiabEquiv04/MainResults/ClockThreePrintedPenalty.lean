/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeGapTransfer

@[expose] public section

/-!
# The printed penalty parameter in the three-local spectral estimate

For [AharonovEtAl2007Adiabatic], Lemma 3.18, printed p. 19, the
penalty J = ε⁻² L⁶ retains an inverse-cubic lower bound once the legal
gap has that lower bound and the circuit length passes an explicit
threshold. The legal gap hypothesis is the one in Lemma 3.12.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The original three-local penalty retains half an inverse-cubic legal gap
for a circuit with at most two active wires per gate and sufficient length. -/
theorem source_three_printed_penalty_gap {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε c s : ℝ) (hε : 0 < ε) (hc : 0 < c) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hwidth : n ≤ 2 * L) (hSize : ε ^ 2 * (8 + 32 / c) ≤ (L : ℝ))
    (hlegal : GapAtLeast (restrict (legalClockEmbed n L) (sourcePath n L hL gates s)
      (legal_clock_embed_isometry n L)) (c / (L : ℝ) ^ 3)) :
    GapAtLeast (sourcePathThree n L hL gates ((ε ^ 2)⁻¹ * (L : ℝ) ^ 6) s)
      ((c / (L : ℝ) ^ 3) / 2) := by
  let ℓ : ℝ := L
  let K := (n : ℝ) + 2 * ℓ
  let γ := c / ℓ ^ 3
  let J := (ε ^ 2)⁻¹ * ℓ ^ 6
  have hℓ : 1 ≤ ℓ := by
    change 1 ≤ (L : ℝ)
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) hL)
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have hK₀ : 0 ≤ K := by positivity
  have hK : K ≤ 4 * ℓ := by
    have hh : (n : ℝ) ≤ 2 * ℓ := by
      change (n : ℝ) ≤ 2 * (L : ℝ)
      exact_mod_cast hwidth
    dsimp only [K]
    linarith
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hl5 : ℓ ≤ ℓ ^ 5 := by
    have hp : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
    calc
      _ = ℓ * 1 := (mul_one _).symm
      _ ≤ ℓ * ℓ ^ 4 := mul_le_mul_of_nonneg_left hp hℓ0.le
      _ = _ := by ring
  have hTerm : 2 * K ^ 2 / γ ≤ (32 / c) * ℓ ^ 5 := by
    calc
      _ ≤ 2 * (4 * ℓ) ^ 2 / γ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK₀ hK 2) (by norm_num)) hγ.le
      _ = _ := by
        dsimp only [γ]
        field_simp [hc.ne', hℓ0.ne']
        ring
  have hJ : 2 * K + 2 * K ^ 2 / γ ≤ J := by
    have hEight : 2 * K ≤ 8 * ℓ := by linarith
    have hEsc : 0 < ε ^ 2 := by positivity
    calc
      _ ≤ 8 * ℓ + (32 / c) * ℓ ^ 5 := add_le_add hEight hTerm
      _ ≤ 8 * ℓ ^ 5 + (32 / c) * ℓ ^ 5 :=
        add_le_add (mul_le_mul_of_nonneg_left hl5 (by norm_num : (0 : ℝ) ≤ 8)) le_rfl
      _ = (8 + 32 / c) * ℓ ^ 5 := by ring
      _ ≤ J := by
        have hh := mul_le_mul_of_nonneg_right (show ε ^ 2 * (8 + 32 / c) ≤ ℓ from hSize)
          (pow_nonneg hℓ0.le 5)
        dsimp only [J]
        rw [← div_eq_inv_mul]
        apply (le_div_iff₀ hEsc).2
        convert hh using 1 <;> ring
  exact source_three_gap_half hL gates J s γ hs₀ hs₁ hγ hJ hlegal

end Qatlib.Papers.AdiabEquiv04.MainResults
