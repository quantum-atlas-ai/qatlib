/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Repetition.Median
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Actual

@[expose] public section

/-!
# Implementing the numerical stopping median with a count of threshold bits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Repetition

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency

variable {N P : ℕ}

/-- The repeated folded-frequency observation requested in Step 2(b). -/
def reading (r : ℕ) (ω : Fin (2 * r + 1) → Fin P) : ℝ :=
  sortedBlockMedian r (fun i => (sourceFold P (ω i) : ℝ))

/-- The stopping event used by CountRel is a strict comparison to one. -/
def fires (r : ℕ) (ω : Fin (2 * r + 1) → Fin P) : Prop := 1 < reading r ω

/-- Firing requires more than half the readings to exceed one. -/
theorem fire_majority (r : ℕ) (ω : Fin (2 * r + 1) → Fin P) (h : fires r ω) :
    r + 1 ≤ (univ.filter (fun i => 1 < sourceFold P (ω i))).card := by
  let v := fun i => (sourceFold P (ω i) : ℝ)
  have hh : 1 < |sortedBlockMedian r v - 0| := by
    rw [sub_zero]
    exact lt_of_lt_of_le h (le_abs_self _)
  have ha := heterogeneous_sorted_median_majority_witness r v 0 1 (by norm_num) hh
  refine ha.trans (card_le_card ?_)
  intro i hi
  have h₁ := (mem_filter.mp hi).2
  rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at h₁
  dsimp only [v] at h₁
  exact mem_filter.mpr ⟨mem_univ _, by exact_mod_cast h₁⟩

/-- If the numerical median stays at or below one, at least half the readings do so. -/
theorem continue_majority (hP : 2 ≤ P) (r : ℕ) (ω : Fin (2 * r + 1) → Fin P)
    (h : ¬ fires r ω) :
    r + 1 ≤ (univ.filter (fun i => ¬ 1 < sourceFold P (ω i))).card := by
  let v := fun i => (sourceFold P (ω i) : ℝ)
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hm : sortedBlockMedian r v ≤ 1 := not_lt.mp h
  have hh : (P : ℝ) - 2 < |sortedBlockMedian r v - P| := by
    rw [abs_of_nonpos (by linarith : sortedBlockMedian r v - P ≤ 0)]
    linarith
  have ha := heterogeneous_sorted_median_majority_witness r v P (P - 2) (by linarith) hh
  refine ha.trans (card_le_card ?_)
  intro i hi
  have h₁ := (mem_filter.mp hi).2
  have hv : v i ≤ P := by
    dsimp only [v]
    have hx := sourceFold_range P (ω i)
    exact_mod_cast (by omega : sourceFold P (ω i) ≤ P)
  rw [abs_of_nonpos (sub_nonpos.mpr hv)] at h₁
  have h₂ : (sourceFold P (ω i) : ℝ) < 2 := by change v i < 2; linarith
  exact mem_filter.mpr ⟨mem_univ _, by
    have : sourceFold P (ω i) < 2 := by exact_mod_cast h₂
    omega⟩

/-- Only a running count of above-threshold readings is required to make the decision. -/
theorem fires_iff (hP : 2 ≤ P) (r : ℕ) (ω : Fin (2 * r + 1) → Fin P) :
    fires r ω ↔ r + 1 ≤ (univ.filter (fun i => 1 < sourceFold P (ω i))).card := by
  refine ⟨fire_majority r ω, fun h => Classical.byContradiction fun hn => ?_⟩
  have hh := continue_majority hP r ω hn
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => 1 < sourceFold P (ω i))
  rw [card_univ, Fintype.card_fin] at hc
  omega

end Qatlib.Papers.QCounting98.MainResults.Repetition
