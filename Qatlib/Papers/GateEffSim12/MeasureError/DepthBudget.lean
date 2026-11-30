/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GateEffSim12.MainResults.ErrorBounds

@[expose] public section

/-!
# Worst-case and expected depth budgets

The hybrid argument of [BerryCleveGharibian2013], Theorems 5.4 and 5.5, is
applied to a finite sequence of linear maps on matrices that can include the
classical record. By propagating discrepancies through the implemented steps,
the charge can be evaluated on the ideal run. For the expected-depth estimate
the continuing mass at step `i` is the ideal probability that the traversal
uses more than `i` tests. Summing these probabilities counts the expected
number of tests, including the initial root test.

The bounds take the trace-norm step estimates and the depth bound for each
trajectory as hypotheses. The compressed measurement operators, coherent
truncation probabilities, and gate counts require separate estimates.

Paper: [arXiv:1211.4637v2](https://arxiv.org/abs/1211.4637v2).
-/

set_option autoImplicit false

namespace Qatlib.Papers.GateEffSim12.MeasureError.DepthBudget

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.GateEffSim12.MainResults.ErrorBounds
  (runSeq runSeq_error_le runSeq_traceNorm_le)

variable {D : ℕ} (actual ideal : ℕ → Operator D →ₗ[ℂ] Operator D)
  (X Y : Operator D) {ε ε₀ : ℝ}

/-- If at most `K ≤ 1 + 2*k*levels` tests are executed and each step incurs
at most `2*ε` error per unit trace norm, the worst-case accumulated trace
norm error is at most `ε₀ + 2*ε*(1 + 2*k*levels)`. The root test is included
even at zero Hamming weight. -/
theorem worst_depth_error_le (K k levels : ℕ) (hK : K ≤ 1 + 2 * k * levels)
    (hε : 0 ≤ ε)
    (ha : ∀ i Z, (actual i Z).traceNorm ≤ Z.traceNorm)
    (hi : ∀ i Z, (ideal i Z).traceNorm ≤ Z.traceNorm)
    (hY : Y.traceNorm ≤ 1) (h₀ : (X - Y).traceNorm ≤ ε₀)
    (hstep : ∀ i Z, (actual i Z - ideal i Z).traceNorm ≤ 2 * ε * Z.traceNorm) :
    (runSeq actual X K - runSeq ideal Y K).traceNorm ≤
      ε₀ + 2 * ε * (1 + 2 * (k : ℝ) * levels) := by
  have hacc := runSeq_error_le actual ideal (fun _ Z => Z) ε ε₀ hε ha hi X Y hY h₀ hstep K
  have hsum : (∑ j ∈ Finset.range K, (runSeq ideal Y j).traceNorm) ≤ (K : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range K, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => runSeq_traceNorm_le ideal hi Y hY j
      _ = _ := by simp
  have hbound : (K : ℝ) ≤ 1 + 2 * (k : ℝ) * levels := by exact_mod_cast hK
  have hε₂ : 0 ≤ 2 * ε := mul_nonneg (by norm_num) hε
  exact hacc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsum.trans hbound) hε₂))

/-- If traversals use at most one root test plus two tests per level per
located one, the error is controlled by the ideal mean Hamming weight
`μ`. The live mass is computed from a finite law on complete trajectories.
This hybrid bound charges the actual step defect on ideal inputs and
propagates that defect through contractive actual steps. -/
theorem expected_depth_error_le {Ω : Type*} [Fintype Ω] (K levels : ℕ)
    (cont : ℕ → Operator D → Operator D)
    (p : Ω → ℝ) (depth weight : Ω → ℕ) {μ : ℝ}
    (hp : ∀ b, 0 ≤ p b) (hpSum : ∑ b, p b = 1)
    (hdepth : ∀ b, depth b ≤ K ∧ depth b ≤ 1 + 2 * weight b * levels)
    (hweight : ∑ b, p b * (weight b : ℝ) ≤ μ)
    (hε : 0 ≤ ε)
    (ha : ∀ i Z, (actual i Z).traceNorm ≤ Z.traceNorm)
    (hi : ∀ i Z, (ideal i Z).traceNorm ≤ Z.traceNorm)
    (hY : Y.traceNorm ≤ 1) (h₀ : (X - Y).traceNorm ≤ ε₀)
    (hstep : ∀ i Z, (actual i Z - ideal i Z).traceNorm ≤ 2 * ε * (cont i Z).traceNorm)
    (hlive : ∀ i < K, (cont i (runSeq ideal Y i)).traceNorm =
      ∑ b, if i < depth b then p b else 0) :
    (runSeq actual X K - runSeq ideal Y K).traceNorm ≤
      ε₀ + 2 * ε * (1 + 2 * (levels : ℝ) * μ) := by
  have hacc := runSeq_error_le actual ideal cont ε ε₀ hε ha hi X Y hY h₀ hstep K
  have hcount (b : Ω) : (∑ i ∈ Finset.range K, if i < depth b then p b else 0) =
      p b * (depth b : ℝ) := by
    have hfilter : (Finset.range K).filter (· < depth b) = Finset.range (depth b) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun hi => ⟨hi.trans_le (hdepth b).1, hi⟩⟩
    rw [← Finset.sum_filter, hfilter]
    simp [mul_comm]
  have hsum : (∑ i ∈ Finset.range K, (cont i (runSeq ideal Y i)).traceNorm) ≤
      1 + 2 * (levels : ℝ) * μ := by
    calc
      _ = ∑ i ∈ Finset.range K, ∑ b, if i < depth b then p b else 0 :=
        Finset.sum_congr rfl fun i hi => hlive i (Finset.mem_range.mp hi)
      _ = ∑ b, p b * (depth b : ℝ) := by rw [Finset.sum_comm]; simp_rw [hcount]
      _ ≤ ∑ b, (p b + (2 * (levels : ℝ)) * (p b * (weight b : ℝ))) := by
        apply Finset.sum_le_sum
        intro b _
        have hb : (depth b : ℝ) ≤ 1 + 2 * (weight b : ℝ) * levels := by
          exact_mod_cast (hdepth b).2
        calc
          _ ≤ p b * (1 + 2 * (weight b : ℝ) * levels) :=
            mul_le_mul_of_nonneg_left hb (hp b)
          _ = _ := by ring
      _ = 1 + (2 * (levels : ℝ)) * ∑ b, p b * (weight b : ℝ) := by
        rw [Finset.sum_add_distrib, hpSum, Finset.mul_sum]
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hweight (mul_nonneg (by norm_num) (Nat.cast_nonneg levels)))
  have hε₂ : 0 ≤ 2 * ε := mul_nonneg (by norm_num) hε
  exact hacc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hε₂))

end Qatlib.Papers.GateEffSim12.MeasureError.DepthBudget
