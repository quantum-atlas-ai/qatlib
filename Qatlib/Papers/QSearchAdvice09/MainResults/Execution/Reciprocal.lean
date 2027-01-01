/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact head and tail decomposition for exponent minus one

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior.Zipf
open Strategy.Unknown
variable {n : ℕ}

theorem split_at {m : ℕ} (hm : m ≤ n) (g h : ℕ → ℝ) :
    ∑ i ∈ range n, (if i < m then g i else h i) =
    ∑ i ∈ range m, g i + ((∑ i ∈ range n, h i) - ∑ i ∈ range m, h i) := by
  have he (i : ℕ) : (if i < m then g i else h i) =
      h i + if i < m then g i - h i else 0 := by split <;> ring
  have hf : (range n).filter (· < m) = range m := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter,hf,sum_sub_distrib]
  ring

/-- The head term in the introductory expression. -/
def head (n : ℕ) := sumPow (-(1/2)) (threshold n) / Real.sqrt (harmSum n)

/-- The remaining harmonic tail, scaled by the uniform query bound. -/
def tail (n : ℕ) :=
  Real.sqrt n / harmSum n * (harmSum n - harmSum (threshold n))

theorem heavy (x : Fin n) :
    Real.sqrt (powerLawProb (-1) n x) =
      ((x.val:ℝ)+1)^(-(1/2:ℝ)) / Real.sqrt (harmSum n) := by
  rw [powerLawProb,normalizer,Real.sqrt_div (by positivity),
    Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  ring_nf

theorem light (x : Fin n) :
    Real.sqrt n * powerLawProb (-1) n x =
      Real.sqrt n / harmSum n * (1/((x.val:ℝ)+1)) := by
  rw [probability,div_eq_mul_inv,one_div,mul_inv]
  ring_nf

theorem decomposition (hn : 1 ≤ n) :
    comparison (powerLawProb (-1) n) = head n + tail n := by
  let g := fun i : ℕ => ((i:ℝ)+1)^(-(1/2:ℝ)) / Real.sqrt (harmSum n)
  let h := fun i : ℕ => Real.sqrt n / harmSum n * (1/((i:ℝ)+1))
  rw [comparison_eq hn]
  calc
    _ = ∑ i : Fin n, if i.val < threshold n then g i.val else h i.val := by
      refine sum_congr rfl fun i _ => ?_
      simp only [exact_weight hn,← boundary hn,heavy,light,g,h]
    _ = ∑ i ∈ range n, if i < threshold n then g i else h i :=
      Fin.sum_univ_eq_sum_range (fun i => if i < threshold n then g i else h i) n
    _ = _ := by
      rw [split_at (range_bound hn).2.1]
      simp only [g,h,← sum_div,← mul_sum,← mul_sub,head,sumPow,tail,harmSum]

end Prior.Zipf

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
