/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Rows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoints and half-circle evaluation for the two cosine rows
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k : ℕ}


/-- Cosine series for a coefficient vector, whose zeroth entry will be zero. -/
def series (a : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ i, a i * Real.cos (i.val * θ)

/-- Coefficient of the r-th cosine in (4.37). -/
def startA (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0 else 1

/-- Coefficient of the r-th cosine in (4.38). -/
def startB (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0 else 1 - 2*i.val/(n:ℝ)

variable [NeZero n]

theorem initial_rows (n : ℕ) [NeZero n] :
    symmetricRow (fejerCoeffs n) = startA n ∧ differenceRow (fejerCoeffs n) = startB n := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  suffices h : ∀ i, symmetricRow (fejerCoeffs n) i = startA n i ∧
      differenceRow (fejerCoeffs n) i = startB n i from
    ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
  intro i
  by_cases hi : i.val = 0
  · simp [symmetricRow, differenceRow, startA, startB, hi]
  simp only [symmetricRow, differenceRow, startA, startB, ite_eq_right hi, fejerCoeffs,
    mirror_val i hi, Nat.cast_sub i.isLt.le]
  constructor <;> field_simp <;> ring

theorem end_rows (n : ℕ) :
    symmetricRow (last n) = 0 ∧ differenceRow (last n) = 0 := by
  have h : ∀ i, symmetricRow (last n) i = 0 ∧ differenceRow (last n) i = 0 := by
    intro i
    by_cases hi : i.val = 0
    · simp [symmetricRow, differenceRow, hi]
    have hl : last n i = 0 := ite_eq_right hi
    simp [symmetricRow, differenceRow, hi, hl, last_mirror i hi]
  exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩

theorem cosine_sum {a b : Fin n → ℝ} (h : separated a b) (θ : ℝ) :
    (laurentEval (mergeRows a b) (point θ)).re = 1 + series a θ + series b θ := by
  rw [real_sum, series, series]
  have h₁ : (1:ℝ) = ∑ i : Fin n, if i = 0 then (1:ℝ) else 0 := by simp
  rw [h₁, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    obtain ⟨ha,hb⟩ := h.1 0 rfl
    simp [he, mergeRows, ha, hb, weight]
  have he : i ≠ 0 := fun e => hi (by rw [e]; rfl)
  simp only [mergeRows, ite_eq_right hi, ite_eq_right he, weight_point hi]
  ring

theorem rows_positive {a b : Fin n → ℝ} (h : separated a b) :
    Positive (mergeRows a b) ↔ ∀ θ ∈ Set.Icc 0 pi, 0 ≤ 1 + series a θ + series b θ := by
  simp only [half_circle, cosine_sum h]

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
