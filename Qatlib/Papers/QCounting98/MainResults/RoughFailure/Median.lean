/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.RoughFailure.Zero
public import Qatlib.Papers.QCounting98.MainResults.Repetition.Accuracy

@[expose] public section

/-!
# Odd numerical repetitions cannot rescue the printed zero-grid branch
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.RoughFailure

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

open Qatlib.Papers.QCounting98.MainResults.Repetition

private def nonzero (z : Fin 4) : ℝ := if z = 0 then 0 else 1

private theorem average_nonzero : roughLaw.expect nonzero = 289 / 1024 := by
  have h : roughLaw.expect nonzero =
      roughLaw.expect (fun z => (1 : ℝ) - if z = 0 then 1 else 0) := by
    congr 1
    funext z
    by_cases hz : z = 0 <;> simp [nonzero, hz]
  rw [h, FinDist.expect]
  simp only [mul_sub, mul_one, sum_sub_distrib, roughLaw.sum_one, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true, zero_probability]
  norm_num

/-- Expected number of nonzero labels, on the original independent batch law. -/
private theorem expected_nonzero (r : ℕ) :
    (batch roughLaw r).expect (fun ω => ∑ i, nonzero (ω i)) =
      (2 * (r : ℝ) + 1) * (289 / 1024) := by
  change (∑ ω : Fin (2*r+1) → Fin 4, roughLaw.probOf ω *
    ∑ i, nonzero (ω i)) = _
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [FinDist.expect_coord roughLaw _ nonzero]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ((2*r+1 : ℕ) : ℝ) * roughLaw.expect nonzero = _
  rw [average_nonzero]
  push_cast
  rfl

private theorem nonzero_witness (r : ℕ) (ω : Fin (2*r+1) → Fin 4)
    (hm : medianCount 16 r ω ≠ 0) :
    (r : ℝ) + 1 ≤ ∑ i, nonzero (ω i) := by
  have h := heterogeneous_sorted_median_majority_witness r (fun i => result 16 (ω i))
    0 0 (by norm_num) (by rw [sub_zero]; exact abs_pos.mpr hm)
  have he : r + 1 ≤ (univ.filter (fun i => ω i ≠ 0)).card := by
    apply h.trans
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro hz
    have hh := (mem_filter.mp hi).2
    simp [hz, result, foldedEstimate, sourceFold] at hh
  have hf (i) : nonzero (ω i) = if ω i ≠ 0 then 1 else 0 := by
    by_cases hh : ω i = 0 <;> simp [hh, nonzero]
  simp_rw [hf]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast he

/-- For every odd number of fresh rough runs the probability of a nonzero median is
strictly below `289/512`. This bound needs no normal approximation. -/
theorem median_nonzero (r : ℕ) :
    chance (batch roughLaw r) (fun ω => medianCount 16 r ω ≠ 0) < 289 / 512 := by
  let p := batch roughLaw r
  let E := fun ω => medianCount 16 r (P := 4) ω ≠ 0
  have h : ((r : ℝ) + 1) * chance p E ≤ (2 * (r : ℝ) + 1) * (289 / 1024) := by
    rw [← of_indicator, ← scale_average, ← expected_nonzero r]
    apply average_bound
    intro ω
    by_cases he : E ω
    · rw [ite_eq_left he, mul_one]
      exact nonzero_witness r ω he
    rw [ite_eq_right he, mul_zero]
    exact sum_nonneg fun i _ => by unfold nonzero; split <;> norm_num
  have hp : 0 < (r : ℝ) + 1 := by positivity
  change chance p E < _
  exact (mul_lt_mul_iff_right₀ hp).mp (h.trans_lt (by linarith))

end Qatlib.Papers.QCounting98.MainResults.RoughFailure
