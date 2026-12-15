/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces

@[expose] public section

/-!
# Concentration of parity scores under readout noise

[VanDenBergMinevTemme2022], Eq. (6), bounds the deviation of an independent
sample mean from its expectation. Each shot in Protocol 1 contributes a
signed parity score. The theorem applies to any finite record distribution
and score in the same interval, including readout errors absorbed in the
record distribution. It treats a single sample mean before calibration.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ReadoutModel20.ParityTail

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open scoped BigOperators

/-- The average of the signed scores from the readout records. -/
def sampleMean {X : Type} (N : ℕ) (score : X → ℝ) (records : Fin N → X) : ℝ :=
  weightedSum (fun _ : Fin N => (N : ℝ)⁻¹) (fun _ => score) records

/-- For a positive number of independent shots with the same score law in
`[-1, 1]`, the absolute sample-mean deviation has probability at most
`2 * exp (-N * α² / 2)`. -/
theorem parity_mean_tail_le {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (score : X → ℝ) (hscore : ∀ x, score x ∈ Set.Icc (-1 : ℝ) 1)
    (N : ℕ) (hN : 0 < N) (α : ℝ) (hα : 0 < α) :
    eventMass (independent (fun _ : Fin N => p))
      (fun records => α ≤ |sampleMean N score records - p.expect score|) ≤
      2 * Real.exp (-(N : ℝ) * α ^ 2 / 2) := by
  let w : Fin N → ℝ := fun _ => (N : ℝ)⁻¹
  let f : Fin N → X → ℝ := fun _ => score
  let a : Fin N → ℝ := fun _ => -1
  let b : Fin N → ℝ := fun _ => 1
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmean : (independent (fun _ : Fin N => p)).expect (weightedSum w f) =
      p.expect score := by
    rw [ProbabilityInterfaces.independent_weighted_expectation]
    simp only [w, f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hwidth : (∑ i, w i ^ 2 * (b i - a i) ^ 2) = 4 / (N : ℝ) := by
    simp only [w, a, b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have htail := ProbabilityInterfaces.independent_weighted_hoeffding (fun _ : Fin N => p) w f a b α
    (fun _ => by norm_num [a, b]) (fun _ x => hscore x) hα
    (by rw [hwidth]; positivity)
  rw [hmean, hwidth] at htail
  have hexponent : -2 * α ^ 2 / (4 / (N : ℝ)) = -(N : ℝ) * α ^ 2 / 2 := by
    field_simp
    ring
  rw [hexponent] at htail
  exact htail

end Qatlib.Papers.ReadoutModel20.ParityTail
