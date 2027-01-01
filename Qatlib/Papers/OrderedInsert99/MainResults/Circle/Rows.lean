/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Cosines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating the two cosine rows at every step of invariant insertion
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k : ℕ}


/-- Symmetric and skew cosine coefficients in (4.33) and (4.34).
Both rows have no constant coefficient. -/
def separated (a b : Fin n → ℝ) : Prop :=
  (∀ i, i.val = 0 → a i = 0 ∧ b i = 0) ∧
  (∀ i, a (mirrorIndex i) = a i ∧ b (mirrorIndex i) = -b i)

/-- Symmetric part of the nonconstant terms with cosine normalization. -/
def symmetricRow (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0 else u i + u (mirrorIndex i)

/-- Antisymmetric part of the nonconstant terms with cosine normalization. -/
def differenceRow (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0 else u i - u (mirrorIndex i)

/-- Laurent coefficients of one plus the two cosine rows. -/
def mergeRows (a b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then 1 else (a i + b i)/2

theorem separate (u : Fin n → ℝ) : separated (symmetricRow u) (differenceRow u) := by
  refine ⟨fun i h => by simp [symmetricRow, differenceRow, h], ?_⟩
  intro i
  by_cases hi : i.val = 0
  · have h : mirrorIndex i = i := by simp [mirrorIndex, hi]
    simp [h, differenceRow, hi]
  have hh : (mirrorIndex i).val ≠ 0 := by rw [mirror_val i hi]; omega
  simp only [symmetricRow, differenceRow, ite_eq_right hi, ite_eq_right hh,
    mirrorIndex_involutive i]
  constructor <;> ring

theorem recover_rows {a b : Fin n → ℝ} (h : separated a b) :
    symmetricRow (mergeRows a b) = a ∧ differenceRow (mergeRows a b) = b := by
  suffices he : ∀ i, symmetricRow (mergeRows a b) i = a i ∧
      differenceRow (mergeRows a b) i = b i from
    ⟨funext fun i => (he i).1, funext fun i => (he i).2⟩
  intro i
  by_cases hi : i.val = 0
  · simp [symmetricRow, differenceRow, hi, (h.1 i hi).1, (h.1 i hi).2]
  have hm : (mirrorIndex i).val ≠ 0 := by rw [mirror_val i hi]; omega
  simp only [symmetricRow, differenceRow, mergeRows, ite_eq_right hi, ite_eq_right hm,
    (h.2 i).1, (h.2 i).2]
  constructor <;> ring

variable [NeZero n]

theorem merge_separated {u : Fin n → ℝ} (h : u 0 = 1) :
    mergeRows (symmetricRow u) (differenceRow u) = u := by
  funext i
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    simp [he, mergeRows, h]
  simp only [mergeRows, symmetricRow, differenceRow, ite_eq_right hi]
  ring

theorem match_rows (t : ℕ) {u v : Fin n → ℝ} (hu : u 0 = 1) (hv : v 0 = 1) :
    matchAt t u v ↔ if 2 ∣ t then symmetricRow u = symmetricRow v
      else differenceRow u = differenceRow v := by
  rw [match_iff, hu, hv, and_iff_right rfl]
  by_cases ht : 2 ∣ t
  · simp only [ht, ite_true]
    constructor
    · intro h
      funext i
      by_cases hi : i.val = 0
      · simp [symmetricRow, hi]
      simp only [symmetricRow, ite_eq_right hi]
      linarith only [h i hi]
    · intro h i hi
      have he := congrFun h i
      simp only [symmetricRow, ite_eq_right hi] at he
      linarith only [he]
  · simp only [ht, ite_false]
    constructor
    · intro h
      funext i
      by_cases hi : i.val = 0
      · simp [differenceRow, hi]
      simp only [differenceRow, ite_eq_right hi]
      linarith only [h i hi]
    · intro h i hi
      have he := congrFun h i
      simp only [differenceRow, ite_eq_right hi] at he
      linarith only [he]

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
