/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The right-hand coherent comparison for the cubic example
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Real Set
variable {s p D : ℝ}

/-- Slope magnitude of the leading cost on the right of one half,
in units of the number of ordered spectator pairs. -/
def fall (p : ℝ) := (1-p)*(7*p-3)/2

/-- Matching kinetic and potential coefficients to a product
Hamiltonian with bias p and level spacing D. -/
def Matched (s p D : ℝ) : Prop :=
  p ∈ Ico (1/2:ℝ) 1 ∧ D * √(p*(1-p)) = (1-s)/4 ∧ D*(2*p-1) = s*fall p

/-- For every nonterminal interpolation parameter a matching
product state exists in the right half. -/
theorem matched (hs : s ∈ Ico (0:ℝ) 1) : ∃ p D, Matched s p D := by
  let f (p : ℝ) := (1-s)/4*(2*p-1) - s*fall p*√(p*(1-p))
  have hc : Continuous f := by unfold f fall; fun_prop
  have hl : f (1/2) ≤ 0 := by
    have h : 0 ≤ s := hs.1
    unfold f fall
    norm_num
    positivity
  have hr : 0 < f 1 := by
    unfold f fall
    simp
    linarith [hs.2]
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc (show (1/2:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc (f (1/2)) (f 1) from ⟨hl,hr.le⟩)
  have hh : p < 1 := lt_of_le_of_ne hp.2 (by intro h; rw [← h,he] at hr; exact lt_irrefl _ hr)
  have h₀ : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have h₁ := sub_pos.mpr hh
  have hz : 0 < √(p*(1-p)) := by positivity
  refine ⟨p,(1-s)/4/√(p*(1-p)),⟨hp.1,hh⟩,div_mul_cancel₀ _ hz.ne',?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff hz.ne']
  exact sub_eq_zero.mp he

/-- The comparison parameter is always an interior binomial bias. -/
theorem Matched.interior (h : Matched s p D) : p ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) h.1.1,h.1.2⟩

/-- A lower bound on the level spacing, uniform up to any fixed
distance from the final parameter. -/
theorem Matched.scale (h : Matched s p D) (hs : s < 1) : (1-s)/2 ≤ D := by
  have hq := sub_pos.mpr h.interior.2
  have hp := h.interior.1
  have hr : 0 < √(p*(1-p)) := by positivity
  have hu : √(p*(1-p)) ≤ 1/2 := sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [sq_nonneg (p-1/2)]⟩
  apply le_of_mul_le_mul_right _ hr
  rw [h.2.1]
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs.le)]

/-- The matched level spacing is strictly positive. -/
theorem Matched.positive (h : Matched s p D) (hs : s < 1) : 0 < D :=
  lt_of_lt_of_le (by linarith) (h.scale hs)

/-- The matched level spacing is bounded throughout the interval. -/
theorem Matched.upper (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1) : D ≤ 4 := by
  have hd := h.positive hs.2
  have hp := h.1.1
  have hq := h.1.2
  by_cases hx : p ≤ 3/4
  · have hr : 1/4 ≤ √(p*(1-p)) := by
      apply le_sqrt_of_sq_le
      nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ 1-p by linarith) (by linarith : 0 ≤ p)]
    linarith [h.2.1,mul_le_mul_of_nonneg_left hr hd.le,hs.1]
  · have hu : fall p ≤ 2 := by unfold fall; nlinarith [sq_nonneg (p-1)]
    linarith [mul_le_mul_of_nonneg_left hu hs.1,h.2.2,
      mul_le_mul_of_nonneg_left (le_of_not_ge hx) hd.le,hs.2]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
