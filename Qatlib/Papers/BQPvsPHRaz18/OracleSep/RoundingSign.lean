/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

@[expose] public section

/-!
# Single-coordinate sign encoding in Raz–Tal rounding

The source chooses the mathematical sign +1 with probability
`(1 + trnc x) / 2`. The existing Boolean convention decodes `true` as −1.
The source kernel below keeps that convention and assigns the mass to its
corresponding Boolean outcome.
-/

namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

open MeasureTheory
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

/-- The exact decoded mean when the mass of the negative Boolean sign is `p`. -/
theorem coin_sign_expectation {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∫ b, signVal b ∂coin p) = 1 - 2 * p := by
  have hTrue : Integrable signVal (Measure.dirac true) :=
    integrable_dirac (by finiteness)
  have hFalse : Integrable signVal (Measure.dirac false) :=
    integrable_dirac (by finiteness)
  rw [coin, integral_add_measure (hTrue.smul_measure ENNReal.ofReal_ne_top)
    (hFalse.smul_measure ENNReal.ofReal_ne_top)]
  rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp')]
  simp [smul_eq_mul, signVal]
  ring

/-- Clipping keeps each coordinate inside the closed sign interval. -/
private theorem trnc_bounds (x : ℝ) : -1 ≤ trnc x ∧ trnc x ≤ 1 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- The locked Public kernel has the negated conditional mean with its existing decoding. -/
theorem locked_rounding_expectation (x : ℝ) :
    (∫ b, signVal b ∂coin ((1 + trnc x) / 2)) = -trnc x := by
  obtain ⟨hlo, hhi⟩ := trnc_bounds x
  rw [coin_sign_expectation (by linarith) (by linarith)]
  ring

/-- The source-faithful kernel for one sign in the fixed Boolean convention. -/
noncomputable def roundingCoin (x : ℝ) : Measure Bool := coin ((1 - trnc x) / 2)

/-- The expected decoded sign of the source kernel is the clipped coordinate. -/
theorem rounding_expectation (x : ℝ) :
    (∫ b, signVal b ∂roundingCoin x) = trnc x := by
  obtain ⟨hlo, hhi⟩ := trnc_bounds x
  rw [roundingCoin, coin_sign_expectation (by linarith) (by linarith)]
  ring

/-- A source rounding coin is a probability measure, including at saturation. -/
theorem rounding_coin_probability (x : ℝ) : IsProbabilityMeasure (roundingCoin x) := by
  obtain ⟨hlo, hhi⟩ := trnc_bounds x
  have h0 : 0 ≤ (1 - trnc x) / 2 := by linarith
  have h1 : 0 ≤ 1 - (1 - trnc x) / 2 := by linarith
  constructor
  rw [roundingCoin, coin, Measure.add_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 h1]
  norm_num

end Qatlib.Papers.BQPvsPHRaz18.OracleSep
