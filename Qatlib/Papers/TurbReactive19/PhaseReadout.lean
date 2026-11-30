/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Reactant conversion from finite particle histories

[XuDaleyGiviSomma2019], Eqs. (5)–(7) and (11)–(12), express the conversion
observable as a normalized particle average and decode it from an eigenphase.
The finite history law is supplied as input. The phase accuracy premise is
separate from the deterministic cosine readout bound.

[Paper](https://doi.org/10.1080/13647830.2019.1626025)
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.TurbReactive19

/-- Particle-average fuel mass at time step `step`, with a supplied discrete trajectory. -/
noncomputable def meanFuel {n : ℕ} (fuel : ℕ → Fin n → ℝ) (step : ℕ) : ℝ :=
  (∑ i, fuel step i) / n

/-- The projected fuel observable in the infinitely fast chemistry case, Eq. (7).
The Heaviside value at zero does not affect the product. -/
noncomputable def fastFuel (concentration : ℝ) : ℝ := max concentration 0

/-- Per-history conversion, normalized by the initial mean fuel mass. -/
noncomputable def conversion {n : ℕ} (initial : ℝ)
    (fuel : ℕ → Fin n → ℝ) (step : ℕ) : ℝ :=
  1 - meanFuel fuel step / initial

/-- Mean conversion of the discrete history law. Uniform empirical weights give Eq. (6). -/
noncomputable def expectedConversion {ι : Type*} [Fintype ι] {n : ℕ}
    (mass : ι → ℝ) (initial : ℝ) (fuel : ι → ℕ → Fin n → ℝ) (step : ℕ) : ℝ :=
  ∑ h, mass h * conversion initial (fuel h) step

/-- Normalized history weights let the particle mean be taken before conversion. -/
theorem expected_conversion_eq {ι : Type*} [Fintype ι] {n : ℕ}
    (mass : ι → ℝ) (initial : ℝ) (fuel : ι → ℕ → Fin n → ℝ) (step : ℕ)
    (hmass : ∑ h, mass h = 1) :
    expectedConversion mass initial fuel step =
      1 - (∑ h, mass h * meanFuel (fuel h) step) / initial := by
  simp only [expectedConversion, conversion, mul_sub, mul_one, Finset.sum_sub_distrib,
    mul_div_assoc, Finset.sum_div, hmass]

/-- A nonnegative normalized law and a bounded expected remaining fuel give the source range. -/
theorem expected_conversion_mem {ι : Type*} [Fintype ι] {n : ℕ}
    (mass : ι → ℝ) (initial : ℝ) (fuel : ι → ℕ → Fin n → ℝ) (step : ℕ)
    (hinitial : 0 < initial) (hmass : ∑ h, mass h = 1)
    (hnonneg : ∀ h, 0 ≤ mass h) (hfuel : ∀ h i, 0 ≤ fuel h step i)
    (hremaining : (∑ h, mass h * meanFuel (fuel h) step) ≤ initial) :
    expectedConversion mass initial fuel step ∈ Set.Icc (0 : ℝ) 1 := by
  rw [expected_conversion_eq mass initial fuel step hmass]
  refine ⟨sub_nonneg.mpr ((div_le_one hinitial).mpr hremaining), sub_le_self _ ?_⟩
  exact div_nonneg (Finset.sum_nonneg fun h _ =>
    mul_nonneg (hnonneg h) (div_nonneg (Finset.sum_nonneg fun i _ => hfuel h i)
      (Nat.cast_nonneg n))) hinitial.le

/-- The phase convention on the conversion interval in Eq. (12). -/
noncomputable def conversionPhase (z : ℝ) : ℝ := 2 * Real.arccos z

/-- The principal phase lies in the source interval and recovers the conversion. -/
theorem conversion_phase_spec {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    conversionPhase z ∈ Set.Icc (0 : ℝ) Real.pi ∧
      Real.cos (conversionPhase z / 2) = z := by
  unfold conversionPhase
  refine ⟨⟨mul_nonneg (by norm_num) (Real.arccos_nonneg z), ?_⟩, ?_⟩
  · linarith [Real.arccos_le_pi_div_two.mpr hz.1]
  · rw [show 2 * Real.arccos z / 2 = Real.arccos z by ring]
    exact Real.cos_arccos (by linarith [hz.1]) hz.2

/-- An input phase estimate accurate to one grid spacing yields the cosine error bound.
The phase-estimation circuit and the probability of this event are external premises. -/
theorem conversion_error_of_phase_grid
    {z estimate : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (m : ℕ)
    (hestimate : |estimate - conversionPhase z| ≤ 2 * Real.pi / (2 : ℝ) ^ m) :
    |Real.cos (estimate / 2) - z| ≤ Real.pi / (2 : ℝ) ^ m := by
  rw [← (conversion_phase_spec hz).2]
  calc
    _ ≤ |estimate / 2 - conversionPhase z / 2| := Real.abs_cos_sub_cos_le _ _
    _ = |estimate - conversionPhase z| / 2 := by
      rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 * Real.pi / (2 : ℝ) ^ m) / 2 := by linarith
    _ = _ := by ring

/-- State-preparation calls counted in Eq. (11), with `m` ancillas and `repetitions` runs. -/
def preparationCalls (m repetitions : ℕ) : ℕ := 2 ^ m * repetitions

end Qatlib.Papers.TurbReactive19
