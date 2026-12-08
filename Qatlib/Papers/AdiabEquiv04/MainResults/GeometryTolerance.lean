/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometrySimulation

@[expose] public section

/-!
# Geometrical simulation at any positive tolerance

Theorem 4.1 of [AharonovEtAl2007Adiabatic] quantifies over all
positive accuracy targets. Capping the internal budget gives
positive success probability bounded away from zero and a
polynomial in the inverse of the requested tolerance.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The actual geometric simulation works for every positive requested tolerance.
Its conditional branch succeeds with probability at least one half. -/
theorem geometry_positive_tolerance {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (ε : ℝ) (hε : 0 < ε) :
    let a := min ε (1 / 2)
    let P := ⌈(R : ℝ) / (a / 4)⌉₊
    let M := clockLength n (R + P)
    let J := geometryPrintedPenalty M (a / 16)
    let T := 1057536 * (M : ℝ) ^ 8 / (a / 8)
    let k : Fin (M + 1) := ⟨clockLength n R, by
      dsimp only [M]
      rw [ArrangedCircuit.padded_length]
      omega⟩
    let ψ := geometryEvolution h (C.padRounds P) J T
    0 < T ∧ IsNormalized ψ ∧
      max (1 / 2) (1 - ε) ≤ normSq (geometryAcceptVector k ψ) ∧
      IsDensityMatrix (geometryOutcome k ψ) ∧
      StateClose (geometryOutcome k ψ) (C.logicalHistory (clockLength n R) (fun _ => 0)) ε ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → T * ‖(geometryPath h (C.padRounds P) J s).mat‖ ≤
        (25380864 * (6 : ℝ) ^ 15 * (8 : ℝ) ^ 3) *
          (clockLength n R : ℝ) ^ 15 * (2 + ε⁻¹) ^ 18 := by
  intro a P M J T k ψ
  have ha : 0 < a := lt_min hε (by norm_num)
  have ha' : a ≤ 1 / 2 := min_le_right _ _
  have hae : a ≤ ε := min_le_left _ _
  have hParam : a / 8 / 2 = a / 16 := by ring
  have H := geometry_arranged_simulation h hL C a ha (ha'.trans (by norm_num))
  dsimp only at H
  rw [hParam] at H
  obtain ⟨hT, hNorm, _, hProb, hDensity, hOut, hCost⟩ := H
  obtain ⟨hH, hErr⟩ := hOut
  have hActual : 1 - a ≤ normSq (geometryAcceptVector k ψ) := hProb
  have hHalf := (show (1 / 2 : ℝ) ≤ 1 - a by linarith only [ha']).trans hActual
  have hProb' := (sub_le_sub_left hae 1).trans hActual
  refine ⟨hT, hNorm, max_le hHalf hProb', hDensity, ⟨hH, hErr.trans hae⟩,
    fun s hs hs' => (hCost s hs hs').trans ?_⟩
  have hi : a⁻¹ ≤ 2 + ε⁻¹ := by
    by_cases he : ε ≤ 1 / 2
    · dsimp only [a]
      rw [min_eq_left he]
      linarith
    · dsimp only [a]
      rw [min_eq_right (le_of_not_ge he)]
      have h := inv_nonneg.mpr hε.le
      linarith only [h, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
  simp only [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr ha.le) hi 18) (by positivity)

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
