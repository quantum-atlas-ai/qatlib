/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Signal

@[expose] public section

/-!
# Independent preparations drawn from the same unknown finite ensemble
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Pair

open Word Modes Profile
open Real (pi sqrt sin cos)
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements

variable {d : ℝ}
open Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials
open Finset

variable {I : Type} [Fintype I]

/-- Marginal over a new draw of the initial state. -/
def marginal (μ : I → ℝ) (p : I → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i, μ i * p i t

/-- The gap mixture commutes with averaging over the fresh input. -/
theorem commute (d : ℝ) (μ : I → ℝ) (p : I → ℕ → ℝ) (t : ℕ) :
    second d (marginal μ p) t = ∑ i, μ i * second d (p i) t := by
  unfold second mix marginal
  simp only [mul_add,mul_sum,sum_add_distrib]
  congr 1
  · exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  · exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

/-- A convex mixture of observed probabilities is itself a probability. -/
theorem convex (μ f : I → ℝ) (hp : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, μ i * f i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun i _ => mul_nonneg (hp i) (hf i).1,
    le_trans (sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (hf i).2) hm.le⟩

/-- The success of the two-run protocol dominates half the mean of the
input-specific real envelopes, even for a new draw on the second run. -/
theorem ensemble (hd : 0 < d) (hu : d < pi)
    (μ : I → ℝ) (hp : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1)
    (p : I → ℕ → ℝ) (A D φ : I → ℝ)
    (h : ∀ i, signal d (A i) (D i) (φ i) (p i)) (t : ℕ) :
    let q := marginal μ p
    let P := ∑ i, μ i * (A i + D i)
    let u := pairSuccess (q t) (second d q t)
    P/2 ≤ ∑ i, μ i * A i ∧ (∑ i, μ i * A i) ≤ u ∧
      u ≤ 1 ∧ 1-u = (1-q t)*(1-second d q t) := by
  intro q P u
  have ha : q t ∈ Set.Icc (0:ℝ) 1 := convex μ _ hp hm (fun i => (interval (h i) t).1)
  have hb : second d q t ∈ Set.Icc (0:ℝ) 1 := by
    rw [show q = marginal μ p from rfl,commute]
    exact convex μ _ hp hm (fun i => mixed hd hu (h i) t)
  obtain ⟨h₁,h₂,h₃⟩ := product_law ha hb
  refine ⟨?_,?_,h₂,h₃⟩
  · unfold P
    rw [sum_div]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (h i).2.1 (hp i)]
  have he : firstChance (rate d) * q t + (1-firstChance (rate d)) * second d q t =
      ∑ i, μ i * A i := by
    unfold q
    rw [commute,marginal,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← identity hd hu (h i) t]
    ring
  obtain ⟨hl,hr⟩ := first_mem (rate_range hd hu).1 (rate_range hd hu).2
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp h₁
  unfold u
  linarith only [he,mul_le_mul_of_nonneg_left h₄ hl,
    mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hr)]

end Qatlib.Papers.RecurGrover00.MainResults.Pair
