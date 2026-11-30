/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NeutronDiff26.MainResults.Framework.DiscreteModel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Spectrum of the trilinear element mass matrix

The eight modes of the explicit cube mass matrix are tensor products of
the constant and alternating modes in each coordinate. They give sharp
Rayleigh bounds in the coefficient Euclidean norm, uniformly in the
positive side length. This proves the spectral calculation in
[arXiv:2604.05098v2](https://arxiv.org/abs/2604.05098v2), Lemma 5, Eq. (38).
The derivation of the entries from the element integrals is outside this module.
-/

public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.NeutronDiff26.MainResults

open Matrix
open Qatlib.Papers.NeutronDiff26.MainResults.Framework

/-- The constant mode has index zero in each coordinate. An index of one
selects the alternating mode in that coordinate. -/
private def cubeMode (k p : Cube8) : ℝ :=
  (if k.1.1 = 1 ∧ p.1.1 = 1 then -1 else 1) *
  (if k.1.2 = 1 ∧ p.1.2 = 1 then -1 else 1) *
  (if k.2 = 1 ∧ p.2 = 1 then -1 else 1)

/-- The unscaled eigenvalue multiplies the one-dimensional eigenvalues,
three for a constant mode and one for an alternating mode. -/
private def cubeModeWeight (k : Cube8) : ℝ :=
  (if k.1.1 = 0 then 3 else 1) *
  (if k.1.2 = 0 then 3 else 1) *
  (if k.2 = 0 then 3 else 1)

/-- Parseval's identity in the cube modes, whose squared lengths are eight. -/
private theorem cube_parseval (x : Cube8 → ℝ) :
    ∑ k, (cubeMode k ⬝ᵥ x) ^ 2 = 8 * sumSq x := by
  simp [cubeMode, dotProduct, sumSq, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The element energy is diagonal in the cube modes. -/
private theorem cube_mass_energy (h : ℝ) (x : Cube8 → ℝ) :
    rayleigh (cubeMassMatrix h) x =
      (h ^ 3 / 216) * ((∑ k, cubeModeWeight k * (cubeMode k ⬝ᵥ x) ^ 2) / 8) := by
  simp [rayleigh, cubeMassMatrix, cubeMassPattern, cubeModeWeight, cubeMode,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The local mass spectrum lies between `h³ / 216` and `h³ / 8`,
expressed as a quadratic-form bound against the squared Euclidean norm. -/
theorem cube_mass_rayleigh_between (h : ℝ) (hh : 0 < h) :
    RayleighBetween (cubeMassMatrix h) (h ^ 3 / 216) (h ^ 3 / 8) := by
  intro x
  have hweight (k : Cube8) : 1 ≤ cubeModeWeight k ∧ cubeModeWeight k ≤ 27 := by
    rcases k with ⟨⟨i, j⟩, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [cubeModeWeight]
  have hlo : ∑ k, (cubeMode k ⬝ᵥ x) ^ 2 ≤
      ∑ k, cubeModeWeight k * (cubeMode k ⬝ᵥ x) ^ 2 := by
    apply Finset.sum_le_sum
    intro k _
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hweight k).1 (sq_nonneg (cubeMode k ⬝ᵥ x))
  have hhi : ∑ k, cubeModeWeight k * (cubeMode k ⬝ᵥ x) ^ 2 ≤
      27 * ∑ k, (cubeMode k ⬝ᵥ x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hweight k).2 (sq_nonneg (cubeMode k ⬝ᵥ x))
  rw [cube_parseval] at hlo hhi
  rw [cube_mass_energy]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  · calc
      _ ≤ (h ^ 3 / 216) * (27 * (8 * sumSq x) / 8) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhi (by norm_num)) (by positivity)
      _ = _ := by ring

/-- The alternating and constant cube modes are nonzero eigenvectors
at the lower and upper Rayleigh endpoints, respectively. -/
theorem cube_mass_endpoints (h : ℝ) :
    ∃ u v : Cube8 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧
      cubeMassMatrix h *ᵥ u = (h ^ 3 / 216) • u ∧
      cubeMassMatrix h *ᵥ v = (h ^ 3 / 8) • v := by
  refine ⟨cubeMode ((1, 1), 1), cubeMode ((0, 0), 0), ?_, ?_, ?_, ?_⟩
  · intro he
    have h0 := congrFun he (((0, 0), 0) : Cube8)
    norm_num [cubeMode] at h0
  · intro he
    have h0 := congrFun he (((0, 0), 0) : Cube8)
    norm_num [cubeMode] at h0
  all_goals
    funext p
    rcases p with ⟨⟨i, j⟩, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [cubeMassMatrix, cubeMassPattern, cubeMode, mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

end Qatlib.Papers.NeutronDiff26.MainResults
