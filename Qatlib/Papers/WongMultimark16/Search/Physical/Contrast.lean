/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BinaryProbability
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp contrast bounds for a detuned complete-graph search

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {a b c d t β ω : ℝ} {n k : ℕ}


/-- Mismatch relative to the accepted-state amplitude. -/
def scaledError (β c : ℝ) := (β-1)/c

/-- Undo the normalization of the detuning. -/
theorem scaled_mul (β : ℝ) (hc : 0 < c) : scaledError β c * c = β-1 :=
  div_mul_cancel₀ _ hc.ne'

/-- Normalized count error in the half-gap discriminant. -/
theorem scaled_frequency (β : ℝ) (hc : 0 < c) :
    frequency β c = c * Real.sqrt ((scaledError β c)^2/4+β) := by
  conv_rhs => lhs; rw [← Real.sqrt_sq hc.le]
  rw [← Real.sqrt_mul (sq_nonneg _),frequency,bias,scaledError]
  congr 1
  field_simp
  ring

/-- The same contrast written without any inverse powers of c. -/
theorem contrast_eq (hb : 0 < β) (hc : 0 < c) :
    contrast β c = (4*β)/((scaledError β c)^2+4*β) := by
  rw [contrast,frequency_sq hb,scaledError,bias]
  field_simp
  ring

/-- The residual loss to the peak depends quadratically on detuning. -/
theorem contrast_loss (hb : 0 < β) (hc : 0 < c) :
    (scaledError β c)^2 * contrast β c = 4*β*(1-contrast β c) := by
  rw [contrast_eq hb hc]
  field_simp
  ring

/-- The contrast is an amplitude-independent number in the unit interval. -/
theorem contrast_range (hb : 0 < β) (hc : 0 < c) :
    0 < contrast β c ∧ contrast β c ≤ 1 := by
  rw [contrast_eq hb hc]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The sinusoidal envelope controls every observation time. -/
theorem binary_ceiling (hb : 0 < β) (hc : 0 < c) (ht : c ≤ 1) (t : ℝ) :
    binaryProbability β c t ≤ c^2+(1-c^2)*contrast β c ∧
    binaryProbability β c t ≤ c^2+contrast β c := by
  have hp := (contrast_range hb hc).1
  have hn : c^2 ≤ 1 := (pow_le_pow_left₀ hc.le ht 2).trans_eq (one_pow _)
  have he : Real.sin (frequency β c*t)^2 ≤ 1 := Real.sin_sq_le_one _
  have hu : binaryProbability β c t ≤ c^2+(1-c^2)*contrast β c :=
    add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hn) hp.le) he)
  exact ⟨hu,hu.trans (add_le_add le_rfl
    (mul_le_of_le_one_left hp.le (by linarith [sq_nonneg c])))⟩

/-- No off-resonance finite choice can reach unit probability. -/
theorem binary_unit (hb : 0 < β) (hc : 0 < c) (ht : c < 1)
    (he : binaryProbability β c t = 1) : β = 1 := by
  have hp := (binary_ceiling hb hc ht.le t).1
  have hs := (contrast_range hb hc).2
  have hn : 0 < 1-c^2 := by nlinarith
  have hq : contrast β c = 1 := by
    apply le_antisymm hs
    apply (mul_le_mul_iff_right₀ hn).mp
    linarith
  have hv := contrast_loss hb hc
  rw [hq,mul_one,sub_self,mul_zero] at hv
  have hz : scaledError β c = 0 := by nlinarith
  exact sub_eq_zero.mp ((scaled_mul β hc).symm.trans (by rw [hz,zero_mul]))

/-- A positive lower bound on contrast forces a uniform bound on
the scaled detuning. This estimate does not assume β tends to one. -/
theorem contrast_controls (hb : 0 < β) (hc : 0 < c) (ht : c ≤ 1)
    (ha : 0 < a) (he : a ≤ contrast β c) : |scaledError β c| ≤ max 1 (8/a) := by
  rcases le_or_gt |scaledError β c| 1 with h|h
  · exact h.trans (le_max_left _ _)
  have h₁ : β ≤ 1+|scaledError β c| := by
    have hh := le_abs_self (scaledError β c * c)
    rw [abs_mul,abs_of_pos hc,scaled_mul β hc] at hh
    linarith [mul_le_of_le_one_right (abs_nonneg (scaledError β c)) ht]
  have hn : (scaledError β c)^2*a ≤ 4*β := by
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
    rw [contrast_loss hb hc]
    exact mul_le_of_le_one_right (by positivity) (by linarith [(contrast_range hb hc).1])
  refine le_trans ((le_div_iff₀ ha).mpr ?_) (le_max_right _ _)
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < |scaledError β c|)).mp
  rw [← mul_assoc,← sq,sq_abs]
  linarith

end Qatlib.Papers.WongMultimark16.Search.Physical
