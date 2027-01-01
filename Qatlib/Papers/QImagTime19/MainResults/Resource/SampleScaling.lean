/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.SampledContinuous
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cost of the physical-time sampling budget as the number of rounds grows

For fixed register size N, term count m, total time β, accuracy ε and
failure budget δ, the transported feedback estimate gives a polynomial
upper bound in the cycle count n, even after replaying the measured
prefixes. The prefactor can be very large in N and m. These bounds
count moment preparations and executions of the update gates. They do
not include classical gate selection or readout basis changes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.SampleScaling

open Matrix LocalFilter LatticeSupport LocalSolver SampleBudget PrefixCost
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Synthesis Sequence EmptySupport

variable {N n m q : ℕ} {ε β δ : ℝ}

/-- The single-step reconstruction tolerance shrinks as n to the power −2. -/
theorem tolerance (N n m : ℕ) (β ε : ℝ) :
    feedbackTolerance (transportWeight N n m β) ε =
      feedbackTolerance (transportWeight N 1 m β) ε / (n:ℝ)^2 := by
  have h : transportWeight N n m β = n * transportWeight N 1 m β := by
    unfold transportWeight
    push_cast
    ring
  rw [h]
  simp only [feedbackTolerance,div_eq_mul_inv,_root_.mul_inv_rev,← inv_pow]
  ring

/-- Repetitions per label for n rounds, including the allocation of
the failure probability across all n times m steps. -/
def trials (N n m q : ℕ) (β ε δ : ℝ) :=
  repetitions q (feedbackTolerance (transportWeight N n m β) ε) (δ / (n*m:ℕ))

/-- Uniform fifth power in n, including the integer ceiling. -/
theorem trials_le (hq : q ≤ N) (n m : ℕ) (β ε : ℝ) (hδ : 0 < δ) :
    trials N n m q β ε δ ≤ n^5 * trials N 1 m N β ε δ := by
  let η := feedbackTolerance (transportWeight N 1 m β) ε
  rw [trials,tolerance,repetitions,Nat.ceil_le]
  push_cast
  calc
    _ = (n:ℝ)^5 * (4^q / ((δ / m) * η^2)) := by
      simp only [η,div_eq_mul_inv,_root_.mul_inv_rev,← inv_pow,inv_inv]
      ring
    _ ≤ (n:ℝ)^5 * (4^N / ((δ / m) * η^2)) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq) (by positivity))
        (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [trials,repetitions,one_mul] using Nat.le_ceil (4^N / ((δ / m) * η^2))

/-- Samples to learn the tables, followed by one final output preparation. -/
theorem preparation_bound (T : ℕ → Finset (Fin N)) (m : ℕ) (β ε : ℝ) (hδ : 0 < δ)
    (hq : q ≤ N) (hs : ∀ s < n*m, (T s).card ≤ q) :
    let R := trials N n m q β ε δ
    let R₁ := trials N 1 m N β ε δ
    samples T R (n*m) + 1 ≤ n^6 * (m * 4^N * R₁) + 1 := by
  intro R R₁
  refine (preparations T hs R).trans (Nat.add_le_add_right ?_ 1)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) hq)
    (trials_le hq n m β ε hδ))).trans ?_
  unfold R₁
  exact le_of_eq (by ring)

/-- For every measured history the same gates that realize its update
sequence also fit the replay count. The leading power of n is seven
because a preparation can repeat a prefix of length n times m. -/
theorem replay_bound (T : ℕ → Finset (Fin N)) (A : Table T) (i : Fin N)
    (m : ℕ) (β ε : ℝ) (hδ : 0 < δ) (hq : q ≤ N) (hs : ∀ s < n*m, (T s).card ≤ q)
    (ω : Records T (trials N n m q β ε δ)) :
    let R := trials N n m q β ε δ
    let R₁ := trials N 1 m N β ε δ
    let Y := fun ψ => feedback T A (β/n) ψ (SampledHistory.read T ω)
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ l ≤ n*m, let w := Sequence.schedule gs l
        reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
        GateCount (reflectionCompile w) ≤ l * gateBudget q ∧
        ∀ ψ, output w ψ = Y ψ l) ∧
      executions T R (n*m) gs ≤ n^7 * (4^N * R₁ * m^2 * gateBudget N) +
        (n*m) * gateBudget N := by
  intro R R₁ Y
  obtain ⟨gs,_,hr,_,he⟩ := every_history T i A (β/n) ω hs
  refine ⟨gs,?_,he.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (gateBudget_mono hq)))⟩
  · intro l hl
    obtain ⟨ha,hb,hc,hd⟩ := hr l hl
    refine ⟨ha,hb,hc,?_⟩
    intro ψ
    unfold Y
    rw [SampledHistory.replay]
    exact hd ψ
  · have hh : n*m*(n*m-1)/2 ≤ n*m*(n*m) :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    refine (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) hq) (trials_le hq n m β ε hδ))
      (Nat.mul_le_mul hh (gateBudget_mono hq))).trans ?_
    unfold R₁
    exact le_of_eq (by ring)

end Qatlib.Papers.QImagTime19.MainResults.Resource.SampleScaling
