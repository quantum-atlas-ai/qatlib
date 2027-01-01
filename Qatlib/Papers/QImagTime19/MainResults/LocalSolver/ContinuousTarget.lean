/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.ContinuousBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# End-to-end QITE accuracy for the exact imaginary-time target

The fitted controller reads the actual state. We reserve half the
requested accuracy for the normalized product approximation and
split the other half between localization and fitting. Both phases
of the proof refer to exactly the same number of repetitions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open LatticeSupport CorrelationStep
open LatticeEvolution (radius)

namespace NormalizedProduct

variable {N n m k d : ℕ} [NeZero m] {C β ε v : ℝ} {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {ψ : State (Bits N)}

/-- A common cycle count that meets the product and fitting budgets.
The conservative fitting count can use the full register dimension.
The parameter `B` is the chosen amplification bound. -/
def jointCycles (rule : FitRule) (H : Fin m → Matrix (Bits N) (Bits N) ℂ)
    (β ε B : ℝ) : ℕ :=
  max (productCycles H β (ε/2)) (PauliFit.cycles rule N m β ((ε/2)/B))

/-- Increasing the cycle count to meet the product budget also
preserves the fitting budget. -/
theorem joint_cycles_spec (rule : FitRule) (H : Fin m → Matrix (Bits N) (Bits N) ℂ)
    (hψ : ‖ψ‖ = 1) (hβ : 0 ≤ β) (hε : 0 < ε) {B : ℝ} (hB : 0 < B) :
    let n := jointCycles rule H β ε B
    0 < n ∧ 2*β ≤ n ∧
    ‖imaginaryStep (∑ i, H i) β ψ - trotterSeq H (β/n) ψ (n*m)‖ ≤ ε/2 ∧
    ∀ q ≤ N, m * β^2 / n * rule.rate (2^q) ≤ (ε/2)/B/2 := by
  intro n
  let r := PauliFit.cycles rule N m β ((ε/2)/B)
  have hn : productCycles H β (ε/2) ≤ n := le_max_left _ _
  obtain ⟨hp, ht, he⟩ := product_budget H hψ hβ (half_pos hε) hn
  obtain ⟨hr, -, hb⟩ := PauliFit.cycles_budget rule N m β (by positivity : 0 < (ε/2)/B)
  refine ⟨hp, ht, he, fun q hq => le_trans ?_ (hb q hq)⟩
  have hrn : (r:ℝ) ≤ n := by exact_mod_cast (show r ≤ n from le_max_right _ _)
  have hrate : 0 ≤ rule.rate (2^q) := by
    cases rule <;> simp only [FitRule.rate, FitRule.penalty] <;> positivity
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < r) hrn) hrate

/-- Accuracy for the exact normalized exponential with only ideal
clustering. The `8` from transport is included in `ε/(32B)`. -/
theorem feedback_continuous (rule : FitRule) (p : Fin N ↪ (Fin d → ℤ))
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hβ : 0 ≤ β) (hε : 0 < ε) :
    let B := Real.exp (feedbackExponent (2^N) * β * m)
    let n := jointCycles rule H β ε B
    let v := radius C n m (ε/(32*B))
    let T := regions p S v
    let Y := PauliFit.feedbackRun T rule (terms T H) (β/n) ψ
    (∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s)) →
    ‖imaginaryStep (∑ i, H i) β ψ - Y (n*m)‖ ≤ ε := by
  intro B n v T Y hc
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨hn, ht, -, hb⟩ := joint_cycles_spec rule H hψ hβ hε hB
  let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
  have hq : q ≤ N := min_le_left _ _
  have hr := (PauliFit.feedback_bounds (p := p) (C := C) rule hs hk hh hH hψ hβ hn ht
    (show 0 ≤ v from le_max_left _ _)).1 hc
  have hl := LatticeEvolution.budget (m := m) hC hn (by positivity : 0 < ε / (32*B))
  have hx : Real.exp (feedbackExponent (2^q) * β * m) ≤ B := by
    dsimp only [B]
    gcongr
    exact feedbackExponent_mono (Nat.pow_le_pow_right (by decide) hq)
  refine joint_budget H hψ hβ hε (show productCycles H β (ε/2) ≤ n from le_max_left _ _) ?_
  refine hr.trans (le_trans (mul_le_mul ?_ hx (Real.exp_pos _).le
    (show 0 ≤ (ε/2)/B by positivity)) (div_mul_cancel₀ (ε/2) hB.ne').le)
  have he : 8 * (ε / (32*B)) + (ε/2)/B/2 = (ε/2)/B := by ring
  refine le_trans ?_ he.le
  rw [mul_assoc 8]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) (hb q hq)

/-- Accuracy for the exact normalized exponential when the actually
visited states cluster. The radius uses the smaller amplification
`exp(2βm)` and the full register is used only as a dimension cap. -/
theorem measured_continuous (rule : FitRule) (p : Fin N ↪ (Fin d → ℤ))
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hβ : 0 ≤ β) (hε : 0 < ε) :
    let B := Real.exp (2 * β * m)
    let n := jointCycles rule H β ε B
    let v := radius C n m ((ε/2)/B/2)
    let T := regions p S v
    let Y := PauliFit.feedbackRun T rule (terms T H) (β/n) ψ
    (∀ s < n*m, Clustering p C (Y s)) →
    ‖imaginaryStep (∑ i, H i) β ψ - Y (n*m)‖ ≤ ε := by
  intro B n v T Y hc
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨hn, ht, -, hb⟩ := joint_cycles_spec rule H hψ hβ hε hB
  let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
  have hr := (PauliFit.feedback_bounds (p := p) (C := C) rule hs hk hh hH hψ hβ hn ht
    (show 0 ≤ v from le_max_left _ _)).2 hc
  have hl := LatticeEvolution.budget (m := m) hC hn (by positivity : 0 < (ε/2)/B/2)
  have he := (add_le_add hl (hb q (min_le_left _ _))).trans_eq (add_halves _)
  refine joint_budget H hψ hβ hε (show productCycles H β (ε/2) ≤ n from le_max_left _ _) ?_
  exact hr.trans ((mul_le_mul_of_nonneg_right he hB.le).trans_eq (div_mul_cancel₀ (ε/2) hB.ne'))

end NormalizedProduct

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
