/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Gates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unitary circulant matrices reconstructed from their columns
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {n k j : ℕ}



/-- The matrix with cyclically translated real first column f. -/
def gate (f : Column) : Matrix Z Z ℂ :=
  Matrix.of fun i j => (f (i-j):ℂ)

theorem first_column (f : Column) (i : Z) : gate f i 0 = f i := by simp [gate]

theorem cyclic (f : Column) (i j : Z) : gate f i j = gate f (i-j) 0 := by
  rw [first_column]
  rfl

theorem unitary (f : Column) (hc : ∀ i, corr f f i = if i = 0 then 1 else 0) :
    gate f ∈ Matrix.unitaryGroup Z ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j : 1
  have he : (gate f * star (gate f)) i j = (corr f f (j-i):ℂ) := by
    rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, corr, Complex.ofReal_sum]
    refine Fintype.sum_equiv (Equiv.subLeft i) _ _ ?_
    intro k
    change gate f i k * (gate f)ᴴ k j = ((f (i-k) * f (i-k+(j-i)):ℝ):ℂ)
    rw [show i-k+(j-i) = j-k by abel]
    simp [gate]
  rw [he, hc, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h, sub_eq_zero]

theorem first_unitary (v : Vec) (hv : Valid v) : gate (first v) ∈ Matrix.unitaryGroup Z ℂ :=
  unitary _ (first_corr v hv)

theorem second_unitary (v : Vec) (hv : Valid v) : gate (second v) ∈ Matrix.unitaryGroup Z ℂ :=
  unitary _ (second_corr v hv)

/-- A scalar times a translated real state. -/
def state (a : ℝ) (x : Column) (j : Z) : QState Z := fun i => ((a*x (i-j):ℝ):ℂ)

theorem translated (a : ℝ) (f x : Column) (j : Z) :
    ApplyGate (gate f) (state a x j) = state a (action f x) j := by
  ext i : 1
  rw [ApplyGate, Matrix.mulVec, dotProduct]
  change (∑ y, gate f i y * state a x j y) = ((a * action f x (i-j):ℝ):ℂ)
  rw [action, mul_sum,
    Complex.ofReal_sum]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ ?_
  intro k
  change gate f i k * state a x j k = ((a * (f (i-j-(k-j)) * x (k-j)):ℝ):ℂ)
  rw [show i-j-(k-j) = i-k by abel]
  simp [state, gate]
  ring

end Qatlib.Papers.OrderedInsert99.MainResults.Six
