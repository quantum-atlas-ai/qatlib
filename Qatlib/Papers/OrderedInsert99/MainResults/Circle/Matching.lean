/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Test
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.OrderedSearchSDP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching Laurent coefficients at even and odd query stages
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}



variable [NeZero n]

/-- Equality on the entire alternating grid for query number t. -/
def matchAt (t : ℕ) (u v : Fin n → ℝ) : Prop :=
  ∀ z : ℂ, z^n = (-1:ℂ)^t → laurentEval u z = laurentEval v z

/-- Nonnegativity on the full circle, including points outside the
two query grids. -/
def Positive (u : Fin n → ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (laurentEval u z).re

/-- Symmetry between complementary frequencies. -/
def Symmetric (u : Fin n → ℝ) : Prop := ∀ i, u i = u (mirrorIndex i)

/-- The terminal coefficient vector, whose Laurent evaluation is one. -/
def last (n : ℕ) (i : Fin n) : ℝ := if i.val = 0 then 1 else 0

omit [NeZero n] in
theorem eval_sub (u v : Fin n → ℝ) (z : ℂ) :
    laurentEval (u-v) z = laurentEval u z-laurentEval v z := by
  unfold laurentEval
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val = 0 <;> simp [h,sub_mul]

theorem match_iff (t : ℕ) (u v : Fin n → ℝ) :
    matchAt t u v ↔ u 0 = v 0 ∧ ∀ i : Fin n, i.val ≠ 0 →
      u i-v i = (if 2 ∣ t then (-1:ℝ) else 1)*(u (mirrorIndex i)-v (mirrorIndex i)) := by
  have he : matchAt t u v ↔ ∀ z : ℂ, z ^ n = (-1 : ℂ)^t →
      laurentEval (u-v) z = 0 := by
    simp only [matchAt,eval_sub,sub_eq_zero]
  rw [he,symLaurent_root_vanishing_iff (NeZero.pos n)]
  constructor
  · rintro ⟨h₀,h⟩
    refine ⟨sub_eq_zero.mp h₀,?_⟩
    intro i hi
    rw [mirrorIndex,dite_eq_right hi]
    exact h i.val (by omega) i.isLt
  · rintro ⟨h₀,h⟩
    refine ⟨sub_eq_zero.mpr h₀,?_⟩
    intro j hj hjn
    have hh : (⟨j,hjn⟩:Fin n).val ≠ 0 := by simpa using hj.ne'
    have hc := h ⟨j,hjn⟩ hh
    rw [mirrorIndex,dite_eq_right hh] at hc
    exact hc

theorem first_pos (n : ℕ) [NeZero n] : Positive (fejerCoeffs n) := by
  intro z hz
  rw [fejer_eq_abs_dirichlet_sq hz,Complex.ofReal_re]
  positivity

theorem terminal_value (n : ℕ) [NeZero n] (z : ℂ) :
    laurentEval (last n) z = 1 := by
  unfold laurentEval
  rw [sum_eq_single (0 : Fin n)]
  · simp [last]
  · intro i _ hi
    have h : i.val ≠ 0 := fun he => hi (Fin.ext he)
    simp [h,last]
  · simp

theorem terminal_pos (n : ℕ) [NeZero n] : Positive (last n) := by
  intro z _
  rw [terminal_value]
  norm_num

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
