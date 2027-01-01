/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.LowSites
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The binary entropy cutoff of the terminal estimate

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace EndBand

variable {x y z : Bits n} {q r d μ : ℝ}


/-- Binary entropy in equation (7) of the article. -/
def entropy (q : ℝ) := (-q*Real.log q-(1-q)*Real.log (1-q))/Real.log 2

/-- We use the lower root of the 0.49 entropy equation. -/
def Cut (q : ℝ) := 1/10 < q ∧ q < 1/2 ∧ entropy q = 49/100

/-- An exact integer comparison separates the lower endpoint. -/
theorem entropy_tenth : entropy (1/10) < 49/100 := by
  have h : (10:ℝ)^100 < (2:ℝ)^49 * 9^90 := by norm_num
  have hl := Real.log_lt_log (by norm_num : (0:ℝ)<10^100) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  rw [entropy,div_lt_iff₀ (Real.log_pos (by norm_num)),show (1:ℝ)-1/10 = 9/10 by norm_num,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (10:ℝ) ≠ 0),
    Real.log_div (by norm_num : (9:ℝ) ≠ 0) (by norm_num : (10:ℝ) ≠ 0),Real.log_one]
  linarith

/-- At one half the entropy is exactly one bit. -/
theorem entropy_half : entropy (1/2) = 1 := by
  rw [entropy,show (1:ℝ)-1/2 = 1/2 by norm_num,one_div,Real.log_inv,
    div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  ring

/-- Existence of a cutoff with the original entropy, independently of the graph. -/
theorem cut_exists : ∃ q, Cut q := by
  have hc : ContinuousOn entropy (Icc (1/10:ℝ) (1/2)) := by
    intro x hx
    have ha : x ≠ 0 := by linarith [hx.1]
    have hb : 1-x ≠ 0 := by linarith [hx.2]
    have ht : ContinuousAt entropy x := by
      unfold entropy
      exact (((continuousAt_id.neg.mul (continuousAt_id.log ha)).sub
        ((continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.sub continuousAt_id).log hb)))).div_const _
    exact ht.continuousWithinAt
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (by norm_num : (1/10:ℝ) ≤ 1/2)
    hc (show (49/100:ℝ) ∈ Icc (entropy (1/10)) (entropy (1/2)) from
      ⟨entropy_tenth.le,by rw [entropy_half];norm_num⟩)
  refine ⟨q,hq.1.lt_of_ne ?_,hq.2.lt_of_ne ?_,he⟩
  · intro hq
    rw [← hq] at he
    exact entropy_tenth.ne he
  · intro hq
    rw [hq,entropy_half] at he
    norm_num at he

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
