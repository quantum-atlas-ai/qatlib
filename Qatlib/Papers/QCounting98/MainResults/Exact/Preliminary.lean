/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.GridCapacity

@[expose] public section

/-!
# How the two rough observations select a grid above the strict rounding threshold
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Exact

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefined
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Classical

variable {N : ℕ}

/-- Two independent preliminary Count labels. -/
abbrev Pair (N : ℕ) := Fin (nextCor4RoughGrid N) × Fin (nextCor4RoughGrid N)

/-- The pair probability uses the Boolean-oracle realization of both pilot calls. -/
def pairWeight (hN : 0 < N) (F : Fin N → Bool) (z : Pair N) : ℝ :=
  actualRoughProb hN F z.1 * actualRoughProb hN F z.2

/-- Successful preliminary pairs, defined only to analyse the observed precision. -/
def reliable (N t : ℕ) : Finset (Pair N) :=
  nextCor4Good N t ×ˢ nextCor4Good N t

/-- The entire preliminary law has nonnegative weights. -/
theorem pair_nonneg (hN : 0 < N) (F : Fin N → Bool) (z : Pair N) :
    0 ≤ pairWeight hN F z := by
  unfold pairWeight actualRoughProb
  exact mul_nonneg (measureProb_nonneg _ _) (measureProb_nonneg _ _)

/-- With mass at least `(31/32)^2`, both preliminary estimates are in their windows. -/
theorem reliable_mass (hN : 0 < N) (F : Fin N → Bool) :
    (31 / 32 : ℝ) ^ 2 ≤ ∑ z ∈ reliable N (sourceMarked F).card, pairWeight hN F z := by
  have h : 31 / 32 ≤ ∑ z ∈ nextCor4Good N ((sourceMarked F).card : ℝ),
      firstProb hN (sourceMarked F) z := by
    exact le_trans (by norm_num) (nextCor4_rough_mass hN (sourceMarked F))
  rw [reliable, sum_product]
  simp only [pairWeight, actualRoughProb_eq]
  rw [← sum_mul_sum, ← sq]
  exact pow_le_pow_left₀ (by norm_num) h 2

private theorem chosen_scale {t v : ℝ} (ht : 1 ≤ t) (hu : t ≤ (N : ℝ) / 2)
    (hl : t / 2 ≤ v) (hh : v ≤ 3 * t / 2) :
    16 * sqrt (t * N) ≤ 48 * sqrt ((v + 1) * ((N : ℝ) - v + 1)) := by
  have h : t * N ≤ 9 * ((v + 1) * ((N : ℝ) - v + 1)) := by
    have hm := mul_le_mul (show t / 2 ≤ v + 1 by linarith)
      (show (N : ℝ) / 4 ≤ (N : ℝ) - v + 1 by linarith) (by positivity) (by linarith)
    linarith [mul_nonneg (show 0 ≤ t by linarith) (Nat.cast_nonneg (α := ℝ) N)]
  have hr := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show sqrt 9 = 3 by norm_num] at hr
  linarith

/-- The observed grid automatically exceeds the required scale on the reliable event. -/
theorem reliable_grid (hN : 0 < N) (F : Fin N → Bool)
    (hp : 1 ≤ ((sourceMarked F).card : ℝ)) (ht : ((sourceMarked F).card : ℝ) ≤ N / 2)
    {z : Pair N} (hz : z ∈ reliable N (sourceMarked F).card) :
    16 * sqrt ((sourceMarked F).card * (N : ℝ)) ≤ observedFinalGrid z := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp hz
  have hx := nextCor4_rough_range hN (sourceMarked F) h₁ hp
  have hy := nextCor4_rough_range hN (sourceMarked F) h₂ hp
  have h := chosen_scale hp ht (le_min hx.1 hy.1) ((min_le_left _ _).trans hx.2)
  exact h.trans (Nat.le_ceil _)

/-- Every reliable pair provides the strict precision condition in the proof of Corollary 4. -/
theorem exceeds_threshold (hN : 0 < N) (F : Fin N → Bool)
    (hp : 1 ≤ ((sourceMarked F).card : ℝ)) (ht : ((sourceMarked F).card : ℝ) ≤ N / 2)
    {z : Pair N} (hz : z ∈ reliable N (sourceMarked F).card) :
    pi * (2 + sqrt 6) * sqrt ((sourceMarked F).card * (N : ℝ)) < observedFinalGrid z := by
  have h : pi * (2 + sqrt 6) < 16 := by
    have hs : sqrt 6 ≤ 5 / 2 := Real.sqrt_le_iff.mpr (by norm_num)
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hpos : 0 < ((sourceMarked F).card : ℝ) := by linarith
  exact (mul_lt_mul_of_pos_right h (by positivity)).trans_le (reliable_grid hN F hp ht hz)

end Qatlib.Papers.QCounting98.MainResults.Exact
