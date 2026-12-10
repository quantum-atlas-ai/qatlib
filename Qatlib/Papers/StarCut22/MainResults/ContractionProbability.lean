/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.FixedCenters
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Conditional survival of a cut in uniform star contraction

[ApersEtAl22], Proposition 4.1 and Corollary 4.2, bound the
probability that none of the independently selected edges crosses
a shore. A chord of the logarithm gives the product bound, including
the `3⁻¹²` conditional success probability used for good center sets.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.StarCut22.FixedCenters (uniform_safe_probability)

namespace Qatlib.Papers.StarCut22.MainResults

private theorem log_survival_chord (a q : ℝ) (ha : 0 < a) (haOne : a < 1)
    (hqZero : 0 ≤ q) (hq : q ≤ a) : (q / a) * Real.log (1 - a) ≤ Real.log (1 - q) := by
  have hw : 0 ≤ q / a := div_nonneg hqZero ha.le
  have hc : 0 ≤ 1 - q / a := sub_nonneg.mpr ((div_le_one ha).mpr hq)
  have hcombo : (q / a) • (1 - a) + (1 - q / a) • (1 : ℝ) = 1 - q := by
    simp only [smul_eq_mul]
    have hmul : q / a * a = q := div_mul_cancel₀ q ha.ne'
    linarith only [mul_sub (q / a) 1 a, hmul]
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 - a : ℝ) ∈ Set.Ioi 0 from sub_pos.mpr haOne)
    (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one) hw hc (by ring)
  rw [hcombo] at h
  simpa [smul_eq_mul] using h

/-- The logarithmic product bound for individual failure fractions at most
`a` and total failure fraction at most `b`. -/
theorem survival_probability_log_lower {I : Type*} (s : Finset I) (q : I → ℝ) (a b : ℝ)
    (ha : 0 < a) (haOne : a < 1) (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ a)
    (hbudget : ∑ i ∈ s, q i ≤ b) :
    (b / a) * Real.log (1 - a) ≤ Real.log (∏ i ∈ s, (1 - q i)) := by
  rw [Real.log_prod (fun i hi => sub_ne_zero.mpr ((hq i hi).2.trans_lt haOne).ne')]
  calc
    _ ≤ ((∑ i ∈ s, q i) / a) * Real.log (1 - a) :=
      mul_le_mul_of_nonpos_right (div_le_div_of_nonneg_right hbudget ha.le)
        (Real.log_nonpos (sub_nonneg.mpr haOne.le) (by linarith))
    _ = ∑ i ∈ s, (q i / a) * Real.log (1 - a) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun i hi => log_survival_chord a (q i) ha haOne (hq i hi).1 (hq i hi).2

/-- The constants for a good center set imply conditional survival of at
least `1/3^12`. -/
theorem good_centers_survival_lower {I : Type*} [Fintype I] (q : I → ℝ)
    (hmax : ∀ i, 0 ≤ q i ∧ q i ≤ 2 / 3) (hsum : ∑ i, q i ≤ 8) :
    (1 / 3 : ℝ)^12 ≤ ∏ i, (1 - q i) := by
  have hp : 0 < ∏ i, (1 - q i) := Finset.prod_pos fun i _ =>
    sub_pos.mpr ((hmax i).2.trans_lt (by norm_num))
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [Real.log_pow]
  have h := survival_probability_log_lower Finset.univ q (2 / 3) 8
    (by norm_num) (by norm_num) (fun i _ => hmax i) hsum
  convert h using 2 <;> norm_num

/-- The conditional survival bound applies to the actual uniform choice
space, with the failure fractions calculated by counting unsafe choices. -/
theorem uniform_choices_survival_lower {I : Type*} [Fintype I] [DecidableEq I]
    {Choices : I → Type*} [∀ i, Fintype (Choices i)] [∀ i, Nonempty (Choices i)]
    (safe : (i : I) → Choices i → Prop) [∀ i x, Decidable (safe i x)]
    (hmax : ∀ i, 1 - (Fintype.card {x : Choices i // safe i x} : ℝ) / Fintype.card (Choices i) ≤ 2 / 3)
    (hsum : ∑ i, (1 - (Fintype.card {x : Choices i // safe i x} : ℝ) / Fintype.card (Choices i)) ≤ 8) :
    (1 / 3 : ℝ)^12 ≤
      (Fintype.card {f : (i : I) → Choices i // ∀ i, safe i (f i)} : ℝ) /
        Fintype.card ((i : I) → Choices i) := by
  rw [uniform_safe_probability safe]
  let q : I → ℝ := fun i => 1 - (Fintype.card {x : Choices i // safe i x} : ℝ) / Fintype.card (Choices i)
  have hq (i : I) : 0 ≤ q i ∧ q i ≤ 2 / 3 := by
    refine ⟨sub_nonneg.mpr ?_, hmax i⟩
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast Fintype.card_subtype_le (safe i)
  simpa [q] using good_centers_survival_lower q hq hsum

end Qatlib.Papers.StarCut22.MainResults
