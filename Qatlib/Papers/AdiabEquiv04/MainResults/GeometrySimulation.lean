/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryOutputAccuracy
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryRuntime

@[expose] public section

/-!
# Actual two-dimensional evolution and shape readout

For the Figure 3 arranged circuit of [AharonovEtAl2007Adiabatic],
Theorem 4.1, the geometric path is run once and each particle's
phase is measured. Padding and the two evolution error budgets
give one norm-weighted polynomial-time construction.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Appending the required whole identity rounds increases the length by at most a linear inverse-tolerance factor. -/
theorem geometry_padded_length_bound {n R : ℕ} (hL : 1 ≤ clockLength n R)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let P := ⌈(R : ℝ) / (ε / 4)⌉₊
    (clockLength n (R + P) : ℝ) ≤ 6 * (clockLength n R : ℝ) / ε := by
  intro P
  have hR : 1 ≤ R := by
    by_contra hr
    have hz : R = 0 := by omega
    simp [clockLength, hz] at hL
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hP : (P : ℝ) ≤ (R : ℝ) / (ε / 4) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hp : (P : ℝ) * ε ≤ 4 * (R : ℝ) + ε := by
    have hs := mul_le_mul_of_nonneg_right hP hε.le
    have he : ((R : ℝ) / (ε / 4) + 1) * ε = 4 * (R : ℝ) + ε := by
      field_simp [hε.ne']
    rwa [he] at hs
  have hQ : ((R : ℝ) + P) * ε ≤ 6 * (R : ℝ) := by
    have hE := mul_le_mul_of_nonneg_left hε' (by positivity : 0 ≤ (R : ℝ))
    nlinarith only [hE, hp, hR', hε']
  apply (le_div_iff₀ hε).2
  simp only [clockLength, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 2 * (n : ℝ))]

/-- On any arranged input of length at least ten, one actual physical run at the
prescribed penalty gives a valid conditional logical density and an explicit
norm-weighted polynomial cost in the unpadded length and inverse tolerance. -/
theorem geometry_arranged_simulation {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let P := ⌈(R : ℝ) / (ε / 4)⌉₊
    let M := clockLength n (R + P)
    let e := ε / 8
    let J := geometryPrintedPenalty M (e / 2)
    let T := 1057536 * (M : ℝ) ^ 8 / e
    let k : Fin (M + 1) := ⟨clockLength n R, by
      dsimp only [M]
      rw [ArrangedCircuit.padded_length]
      omega⟩
    let ψ := geometryEvolution h (C.padRounds P) J T
    0 < T ∧ IsNormalized ψ ∧ 0 < normSq (geometryAcceptVector k ψ) ∧
      1 - ε ≤ normSq (geometryAcceptVector k ψ) ∧
      IsDensityMatrix (geometryOutcome k ψ) ∧
      StateClose (geometryOutcome k ψ) (C.logicalHistory (clockLength n R) (fun _ => 0)) ε ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → T * ‖(geometryPath h (C.padRounds P) J s).mat‖ ≤
        (25380864 * (6 : ℝ) ^ 15 * (8 : ℝ) ^ 3) * (clockLength n R : ℝ) ^ 15 / ε ^ 18 := by
  intro P M e J T k ψ
  have hL₁ : 1 ≤ clockLength n R := by omega
  have hM : 10 ≤ M := by dsimp only [M]; rw [ArrangedCircuit.padded_length]; omega
  have he : 0 < e := by dsimp only [e]; positivity
  have he' : e ≤ 1 := by dsimp only [e]; linarith only [hε']
  obtain ⟨hT, hClose, hCost⟩ := geometry_history_runtime h hM (C.padRounds P) e he he'
  have hNorm : IsNormalized ψ := geometry_evolution_normalized h (by omega : 1 ≤ M) (C.padRounds P) J T
  obtain ⟨hSucc, hp, hDensity, hf⟩ := geometry_padded_output h hL₁ C ε hε hε' ψ hClose
  refine ⟨hT, hNorm, hSucc, hp, hDensity, hf, fun s hs hs' => (hCost s hs hs').trans ?_⟩
  have hLen : (M : ℝ) ≤ 6 * (clockLength n R : ℝ) / ε := geometry_padded_length_bound hL₁ ε hε hε'
  calc
    25380864 * (M : ℝ) ^ 15 / e ^ 3 ≤
        25380864 * (6 * (clockLength n R : ℝ) / ε) ^ 15 / e ^ 3 := by gcongr
    _ = _ := by
      dsimp only [e]
      field_simp [hε.ne']

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
