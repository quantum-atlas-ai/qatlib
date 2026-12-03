/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual subspaces after linear Gaussian observations

The kernel of a batch of linear observations intersects each finite
spectral subspace with a dimension loss bounded by the observation
dimension. This gives the subspace witness used by the Rayleigh
minimax argument on each adaptive transcript.
-/

namespace Qatlib.Concepts.FiniteProb.GaussianBounds

/-- Restricting a linear observation map to a finite spectral band can
remove at most the dimension of the observation space from that band. -/
public theorem spectral_band_residual_finrank
    {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (observe : E →ₗ[ℝ] Y) (band : Submodule ℝ E) [FiniteDimensional ℝ band] :
    Module.finrank ℝ band ≤
      Module.finrank ℝ Y + Module.finrank ℝ ↥(band ⊓ LinearMap.ker observe) := by
  let restricted := observe.comp band.subtype
  have hIntersection : (LinearMap.ker restricted).map band.subtype =
      band ⊓ LinearMap.ker observe := by
    dsimp only [restricted]
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
  calc
    _ = Module.finrank ℝ (LinearMap.range restricted) +
        Module.finrank ℝ (LinearMap.ker restricted) :=
      (LinearMap.finrank_range_add_finrank_ker restricted).symm
    _ ≤ _ := by
      rw [← hIntersection, Submodule.finrank_map_subtype_eq]
      exact Nat.add_le_add_right (Submodule.finrank_le (LinearMap.range restricted)) _

/-- If a finite spectral band exceeds the observation dimension by at
least `j`, its unobserved part contains a subspace of dimension at least
`j` with the same Rayleigh lower bound. The observation map may be fixed
after an adaptive transcript has been observed. -/
public theorem adaptive_residual_rayleigh_subspace
    {E Y : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (observe : E →ₗ[ℝ] Y) (band : Submodule ℝ E) [FiniteDimensional ℝ band]
    (j : ℕ) (energy : E → ℝ) (lower : ℝ)
    (hDimension : Module.finrank ℝ Y + j ≤ Module.finrank ℝ band)
    (hEnergy : ∀ x ∈ band, lower * ‖x‖ ^ 2 ≤ energy x) :
    ∃ residual : Submodule ℝ E,
      j ≤ Module.finrank ℝ residual ∧ residual ≤ band ∧ residual ≤ LinearMap.ker observe ∧
        (∀ x ∈ residual, lower * ‖x‖ ^ 2 ≤ energy x) := by
  let residual := band ⊓ LinearMap.ker observe
  have hRank := hDimension.trans (spectral_band_residual_finrank observe band)
  have hBand : residual ≤ band := inf_le_left
  refine ⟨residual, Nat.le_of_add_le_add_left hRank, hBand, inf_le_right, ?_⟩
  intro x hx
  exact hEnergy x (hBand hx)

/-- A spectral tail with decreasing one-observation gains lies above the
affine extension of every interval `[base, base + 1]`. This is the
integer-count supporting-line bound for the stopped experiment. -/
public theorem spectral_tail_support_line
    (tail gain : ℕ → ℝ) (hGain : Antitone gain)
    (hTelescopes : ∀ n, tail n = tail (n + 1) + gain n)
    (base count : ℕ) :
    tail base + ((base : ℝ) - (count : ℝ)) * gain base ≤ tail count := by
  have hForward (d : ℕ) : tail base - (d : ℝ) * gain base ≤ tail (base + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
        have hStep : gain (base + d) ≤ gain base := hGain (Nat.le_add_right _ _)
        have hEq := hTelescopes (base + d)
        simp only [Nat.cast_succ, Nat.add_succ]
        linarith only [ih, hStep, hEq]
  have hBackward (a d : ℕ) :
      tail (a + d) + (d : ℝ) * gain (a + d) ≤ tail a := by
    induction d with
    | zero => simp
    | succ d ih =>
        have hStep : gain (a + d + 1) ≤ gain (a + d) := hGain (Nat.le_succ _)
        have hScaled := mul_le_mul_of_nonneg_left hStep
          (show 0 ≤ (d : ℝ) + 1 by positivity)
        have hEq := hTelescopes (a + d)
        simp only [Nat.cast_succ, Nat.add_succ]
        linarith only [ih, hScaled, hEq]
  rcases le_total base count with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.cast_add]
    linarith only [hForward d]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.cast_add]
    linarith only [hBackward count d]

open scoped BigOperators

/-- A finite law of stopped observation records has mean risk at least
the spectral tail interpolated at its mean budget. The bound uses the
supporting line through `base`, which is exact when the budget is between
`base` and `base + 1`. -/
public theorem stopped_observation_mean_risk_lower
    {ι : Type*} [Fintype ι] (probability risk : ι → ℝ) (count : ι → ℕ)
    (tail gain : ℕ → ℝ) (hGain : Antitone gain)
    (hTelescopes : ∀ n, tail n = tail (n + 1) + gain n)
    (base : ℕ) (budget : ℝ) (hBaseGain : 0 ≤ gain base)
    (hMass : ∑ i, probability i = 1) (hProbability : ∀ i, 0 ≤ probability i)
    (hBudget : (∑ i, probability i * (count i : ℝ)) ≤ budget)
    (hRisk : ∀ i, tail (count i) ≤ risk i) :
    tail base + ((base : ℝ) - budget) * gain base ≤ ∑ i, probability i * risk i := by
  have hSum : (∑ i, probability i *
      (tail base + ((base : ℝ) - (count i : ℝ)) * gain base)) ≤
      ∑ i, probability i * risk i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      ((spectral_tail_support_line tail gain hGain hTelescopes base (count i)).trans (hRisk i))
      (hProbability i)
  have hRemaining : (base : ℝ) - budget ≤
      (base : ℝ) - (∑ i, probability i * (count i : ℝ)) := by
    linarith only [hBudget]
  calc
    _ ≤ tail base + ((base : ℝ) - (∑ i, probability i * (count i : ℝ))) * gain base :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hRemaining hBaseGain)
    _ = (tail base + (base : ℝ) * gain base) * (∑ i, probability i) -
        gain base * (∑ i, probability i * (count i : ℝ)) := by rw [hMass]; ring
    _ = ∑ i, probability i * (tail base + ((base : ℝ) - (count i : ℝ)) * gain base) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := hSum

end Qatlib.Concepts.FiniteProb.GaussianBounds
