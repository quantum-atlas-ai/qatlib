/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LatticeSubexp22.MainResults.LatticeModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Function.Iterate

/-!
# Phase estimation on an approximate eigenvector

[EldarHallgren2022BoundedDistance], Lemmas 10 and 11
([arXiv:2201.13450v1](https://arxiv.org/html/2201.13450v1)).
A one-step approximate eigenvector bound propagates through iterates of an
isometry. The controlled-power branches are orthogonal in the clock index,
so their errors enter the phase-state distance as a root mean square.
The estimate applies before or after any common isometry on that state.
-/

@[expose] public section

open scoped BigOperators
open Qatlib.Papers.LatticeSubexp22.MainResults

namespace Qatlib.Papers.LatticeSubexp22.MainResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The error after `k` isometric iterations is at most `k` times the one-step residual. -/
theorem eigenvector_iterate_error (U : E →ₗᵢ[ℂ] E) (ψ : E) {lam : ℂ} {ε : ℝ}
    (hlam : ‖lam‖ = 1) (h : IsApproximateEigenvector U ψ lam ε) (k : ℕ) :
    ‖((U : E → E)^[k]) ψ - lam ^ k • ψ‖ ≤ (k : ℝ) * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    have hsplit :
        U (((U : E → E)^[k]) ψ) - (lam ^ k * lam) • ψ =
          U (((U : E → E)^[k]) ψ - lam ^ k • ψ) + lam ^ k • (U ψ - lam • ψ) := by
      rw [map_sub, map_smul, smul_sub, smul_smul]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖U (((U : E → E)^[k]) ψ - lam ^ k • ψ)‖ + ‖lam ^ k • (U ψ - lam • ψ)‖ :=
        norm_add_le _ _
      _ = ‖((U : E → E)^[k]) ψ - lam ^ k • ψ‖ + ‖U ψ - lam • ψ‖ := by
        rw [U.norm_map, norm_smul, norm_pow, hlam, one_pow, one_mul]
      _ ≤ (k : ℝ) * ε + ε := add_le_add ih h
      _ = _ := by ring

/-- The sum of squared clock labels is at most one third of the cubed clock size. -/
theorem clock_square_sum_bound (T : ℕ) :
    3 * (∑ k : Fin T, (k.val : ℝ) ^ 2) ≤ (T : ℝ) ^ 3 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) T]

/-- The normalized clock-state distance is at most `T ε / √3`.
Each clock label compares the actual power of `U` to the ideal scalar power. -/
theorem normalized_phase_clock_error (U : E →ₗᵢ[ℂ] E) (ψ : E) {lam : ℂ} {ε : ℝ}
    (hlam : ‖lam‖ = 1) (h : IsApproximateEigenvector U ψ lam ε) {T : ℕ} (hT : 0 < T) :
    phaseStateNorm T (fun k => ((U : E → E)^[k.val]) ψ - lam ^ k.val • ψ) /
      Real.sqrt (T : ℝ) ≤ (T : ℝ) * ε / Real.sqrt 3 := by
  have hε : 0 ≤ ε := (norm_nonneg (U ψ - lam • ψ)).trans h
  have hTReal : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum : (∑ k : Fin T, ‖((U : E → E)^[k.val]) ψ - lam ^ k.val • ψ‖ ^ 2) ≤
      (T : ℝ) ^ 3 * ε ^ 2 / 3 := by
    calc
      _ ≤ ∑ k : Fin T, ((k.val : ℝ) * ε) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        exact pow_le_pow_left₀ (norm_nonneg _) (eigenvector_iterate_error U ψ hlam h k.val) 2
      _ = (∑ k : Fin T, (k.val : ℝ) ^ 2) * ε ^ 2 := by
        simp only [mul_pow, Finset.sum_mul]
      _ ≤ _ := by
        have hclock := mul_le_mul_of_nonneg_right (clock_square_sum_bound T) (sq_nonneg ε)
        nlinarith only [hclock]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hTReal)).2
  calc
    phaseStateNorm T (fun k => ((U : E → E)^[k.val]) ψ - lam ^ k.val • ψ) ≤
        Real.sqrt ((T : ℝ) ^ 3 * ε ^ 2 / 3) := Real.sqrt_le_sqrt hsum
    _ = (T : ℝ) * ε / Real.sqrt 3 * Real.sqrt (T : ℝ) := by
      rw [Real.sqrt_div (by positivity),
        show (T : ℝ) ^ 3 * ε ^ 2 = (T : ℝ) * ((T : ℝ) * ε) ^ 2 by ring,
        Real.sqrt_mul hTReal.le, Real.sqrt_sq (mul_nonneg hTReal.le hε)]
      ring

end Qatlib.Papers.LatticeSubexp22.MainResults
