/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Uniform
public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Budget
public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer a uniform lower bound to a single measurement at small slack
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

/-- Single execution at general mixing and cost angles, tested against (45). -/
def missed (A : E3Instance n) (D : ℕ) (γ β : ℝ) : ℝ :=
  ∑ x with (clauses A).cost x < target D A.numEquations, measWeight A γ β x

private theorem amplitude_le (z w : ℂ) :
    Complex.normSq w ≤ 2 * Complex.normSq z + 2 * Complex.normSq (z - w) := by
  simp only [Complex.normSq_eq_norm_sq]
  have h : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z (z - w)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖z‖ - ‖z - w‖)]

private theorem capture (h : gain D A.numEquations ≤ Real.sqrt A.numEquations / 4)
    (γ β : ℝ) (x : Basis n) :
    tail A.numEquations (score A x) * ((2:ℝ)^n)⁻¹ ≤
      2 * (measWeight A γ β x - if (clauses A).cost x < target D A.numEquations
        then measWeight A γ β x else 0) +
      2 * Complex.normSq (qaoaAmp A γ β x - qaoaAmp A 0 β x) := by
  unfold tail
  split_ifs with hs ht ht
  · rw [cost,target_eq] at ht
    linarith only [ht,h,hs,centered A x,A.objectiveValue_eq x]
  · rw [one_mul,← uniform A β x,sub_zero]
    exact amplitude_le _ _
  · rw [zero_mul,sub_self,mul_zero,zero_add]
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  · rw [zero_mul,sub_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (measWeight_nonneg _ _ _ _))
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))

/-- Below the two-equation margin, every row of the grid has a positive
chance of success. This includes arbitrary degree overestimates. -/
theorem mass (hd : 0 < D) (hx : 10^9 ≤ Real.log D) (hm : 0 < A.numEquations)
    (hs : slack D A.numEquations < 2) {γ : ℝ} (hg : |γ| ≤ width D) (β : ℝ) :
    missed A D γ β ≤ 1 - 1/16384 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    capture (A := A) (modest hd hx hs) γ β x)
  rw [average,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,qaoaNormalized,← Finset.sum_filter] at h
  have he := (distance A γ β).trans (tiny hd hx hs hg)
  unfold missed
  linarith only [many hm,h,he]

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
