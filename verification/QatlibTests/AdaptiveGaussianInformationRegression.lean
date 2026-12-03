module

public import Qatlib.Concepts.FiniteProb.GaussianBounds.AdaptiveGaussianInformation

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A two-mode consumer of the adaptive spectral compression bound
-/

public section

namespace QatlibTests.AdaptiveGaussianInformationRegression

open Qatlib.Concepts.FiniteProb.GaussianBounds
open scoped BigOperators

/-- One linear observation of the two-mode model leaves an invisible unit
vector whose quadratic energy is at least the smaller supplied mode scale
`(h ^ 2 / Real.pi ^ 2) / 4`. -/
theorem centered_volterra_two_mode_residual
    (h : ℝ) (observe : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :
    let first := h ^ 2 / Real.pi ^ 2
    let second := first / 4
    ∃ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ = 1 ∧ observe x = 0 ∧
        second ≤ first * (x 0) ^ 2 + second * (x 1) ^ 2 := by
  let first := h ^ 2 / Real.pi ^ 2
  let second := first / 4
  let energy := fun x : EuclideanSpace ℝ (Fin 2) =>
    first * (x 0) ^ 2 + second * (x 1) ^ 2
  have hFirst : 0 ≤ first := div_nonneg (sq_nonneg h) (sq_nonneg Real.pi)
  have hOrder : second ≤ first := by
    dsimp only [second]
    linarith only [hFirst]
  have hEnergy (x : EuclideanSpace ℝ (Fin 2)) : second * ‖x‖ ^ 2 ≤ energy x := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    calc
      _ = second * (x 0) ^ 2 + second * (x 1) ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hOrder (sq_nonneg (x 0))) le_rfl
  have hDimension : Module.finrank ℝ ℝ + 1 ≤
      Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
    norm_num [CommSemiring.finrank_self, finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨residual, hRank, _, hInvisible, hRayleigh⟩ :=
    adaptive_residual_rayleigh_subspace observe (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      1 energy second hDimension (fun x _ => hEnergy x)
  have hNonzero : residual ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at hRank
    exact (by norm_num : ¬ (1 : ℕ) ≤ 0) hRank
  obtain ⟨x, hx, hxZero⟩ := residual.ne_bot_iff.mp hNonzero
  let u := (‖x‖⁻¹ : ℝ) • x
  have hu : u ∈ residual := residual.smul_mem _ hx
  have hxNorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hxZero
  have huNorm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hxNorm]
  have hResult := hRayleigh u hu
  rw [huNorm, one_pow, mul_one] at hResult
  exact ⟨u, huNorm, LinearMap.mem_ker.mp (hInvisible hu), hResult⟩

/-- In the two-cell leading-mode model, a record law with mean count at most
one and a half has expected risk at least the squared mode scale, given the
pointwise residual-risk bound. -/
theorem two_cells_stopped_risk_at_mean_three_halves
    (h : ℝ) (probability risk : Fin 3 → ℝ) (count : Fin 3 → ℕ)
    (hMass : ∑ i, probability i = 1) (hProbability : ∀ i, 0 ≤ probability i)
    (hBudget : (∑ i, probability i * (count i : ℝ)) ≤ 3 / 2)
    (hRisk : ∀ i, 2 * (h ^ 2 / Real.pi ^ 2) ^ 2 *
      ((2 - count i : ℕ) : ℝ) ≤ risk i) :
    (h ^ 2 / Real.pi ^ 2) ^ 2 ≤ ∑ i, probability i * risk i := by
  let first := h ^ 2 / Real.pi ^ 2
  let scale := 2 * first ^ 2
  let tail := fun n : ℕ => scale * ((2 - n : ℕ) : ℝ)
  let gain := fun n : ℕ => if n < 2 then scale else 0
  have hScale : 0 ≤ scale := mul_nonneg (by norm_num) (sq_nonneg first)
  have hGain : Antitone gain := by
    intro n m hnm
    change (if m < 2 then scale else 0) ≤ (if n < 2 then scale else 0)
    by_cases hm : m < 2
    · have hn := lt_of_le_of_lt hnm hm
      simp only [ite_eq_left hm, ite_eq_left hn, le_refl]
    · by_cases hn : n < 2
      · simpa only [ite_eq_left hn, ite_eq_right hm] using hScale
      · simp only [ite_eq_right hm, ite_eq_right hn, le_refl]
  have hTelescopes (n : ℕ) : tail n = tail (n + 1) + gain n := by
    by_cases hn : n < 2
    · have hSub : 2 - n = (2 - (n + 1)) + 1 := by omega
      simp only [tail, gain, ite_eq_left hn]
      rw [hSub, Nat.cast_add, Nat.cast_one]
      ring
    · have hSub : 2 - n = 0 := by omega
      have hSubNext : 2 - (n + 1) = 0 := by omega
      simp only [tail, gain, ite_eq_right hn, hSub, hSubNext, Nat.cast_zero, mul_zero, add_zero]
  have hGainOne : gain 1 = scale := by norm_num [gain]
  have hTailOne : tail 1 = scale := by norm_num [tail]
  have hBound := stopped_observation_mean_risk_lower probability risk count tail gain hGain
    hTelescopes 1 (3 / 2) (by rw [hGainOne]; exact hScale)
    hMass hProbability hBudget (fun i => hRisk i)
  rw [hGainOne, hTailOne] at hBound
  dsimp only [scale] at hBound
  change first ^ 2 ≤ ∑ i, probability i * risk i
  linarith only [hBound]

end QatlibTests.AdaptiveGaussianInformationRegression
