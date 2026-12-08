/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.QuerySimulation.Acceptance

/-!
# Uniform-input population error of a simulated binary predictor

The output probability of a fixed classifier determines its expected zero-one
loss conditional on the input. An additive acceptance estimator with exceptional
mass δ therefore incurs at most ε + δ excess population error. This statement
quantifies over every conditional label law on the cube.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.UniformSimulation
open Qatlib.Papers.Influence26 (Cube uniformMean)

open Qatlib.Papers.Influence26
open Qatlib.Papers.AADistrib26

variable {n : ℕ}

/-- Conditional disagreement probability for an independent binary prediction of bias p
and a binary label of bias y. -/
def disagreement (p y : ℝ) : ℝ := y * (1 - p) + (1 - y) * p

/-- Uniform-input expected zero-one loss for a fixed probabilistic binary classifier. -/
noncomputable def populationError (p y : Cube n → ℝ) : ℝ :=
  uniformMean fun x => disagreement (p x) (y x)

/-- Truncate a real-valued tree output to the probability interval. -/
noncomputable def clipProbability (z : ℝ) : ℝ := max 0 (min 1 z)

/-- Truncation yields a probability and decreases the distance to any valid target probability. -/
theorem clip_probability_spec (z : ℝ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    clipProbability z ∈ Set.Icc 0 1 ∧ |clipProbability z - p| ≤ |z - p| := by
  constructor
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  by_cases h0 : z ≤ 0
  · rw [clipProbability, min_eq_right (h0.trans zero_le_one), max_eq_left h0,
      abs_of_nonpos (by linarith [hp.1] : 0 - p ≤ 0), abs_of_nonpos (by linarith [hp.1] : z-p ≤ 0)]
    linarith
  by_cases h1 : z ≤ 1
  · simp [clipProbability, min_eq_right h1, max_eq_right (not_le.mp h0).le]
  · rw [clipProbability, min_eq_left (le_of_not_ge h1), max_eq_right zero_le_one,
      abs_of_nonneg (by linarith [hp.2] : 0 ≤ 1-p), abs_of_nonneg (by linarith [hp.2] : 0 ≤ z-p)]
    linarith

/-- Conditional binary loss changes by at most the change of prediction probability. -/
theorem disagreement_lipschitz (p q : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |disagreement p y - disagreement q y| ≤ |p-q| := by
  have hf : |1 - 2*y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
  rw [show disagreement p y - disagreement q y = (p-q)*(1-2*y) by unfold disagreement; ring, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hf (abs_nonneg (p-q))

/-- Additive acceptance error ε away from mass δ controls population error for every
conditional binary label distribution, with the same simulator and no training premise. -/
theorem population_error_of_estimator (p y : Cube n → ℝ) (t : ResponseTree n Bool)
    (hp : ∀ x, p x ∈ Set.Icc 0 1) (hy : ∀ x, y x ∈ Set.Icc 0 1)
    {ε δ : ℝ} (he : 0 ≤ ε) (ht : risk ε p t ≤ δ) :
    |populationError (fun x => clipProbability (t.eval x)) y - populationError p y| ≤ ε + δ := by
  let predicted (x : Cube n) := disagreement (clipProbability (t.eval x)) (y x)
  let actual (x : Cube n) := disagreement (p x) (y x)
  have point (x : Cube n) : |predicted x - actual x| ≤ ε + loss ε p t x := by
    obtain ⟨qc,hclip⟩ := clip_probability_spec (t.eval x) (hp x)
    apply (disagreement_lipschitz _ _ (hy x)).trans
    unfold loss
    split
    · have hb : |clipProbability (t.eval x) - p x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [qc.1,(hp x).2], by linarith [qc.2,(hp x).1]⟩
      linarith
    · rename_i hn; simpa only [add_zero] using hclip.trans (le_of_not_gt hn)
  have mean_sum (f g : Cube n → ℝ) :
      uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
    simp only [uniformMean, Finset.sum_add_distrib, add_div]
  have mass : uniformMean (fun x => ε + loss ε p t x) = ε + risk ε p t := by
    rw [mean_sum, avg_const]; rfl
  have hupper := avg_mono (f := predicted) (g := fun x => actual x + (ε + loss ε p t x))
    (fun x => by linarith [(abs_le.mp (point x)).2])
  have hlower := avg_mono (f := actual) (g := fun x => predicted x + (ε + loss ε p t x))
    (fun x => by linarith [(abs_le.mp (point x)).1])
  rw [mean_sum, mass] at hupper hlower
  change |uniformMean predicted - uniformMean actual| ≤ ε + δ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Qatlib.Papers.Influence26.UniformSimulation
