/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Trajectory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The printed columns as exact decimal data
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


/-- The first column of V₁ in (4.45) in units of 10⁻⁴. -/
def printed₁ : Z → ℤ := ![7572, -3473, -34, -640, -1367, -2011, 2428, 3473, 34, 640, 1367, 2011]

/-- The first column of V₂ in (4.45) in units of 10⁻⁴. -/
def printed₂ : Z → ℤ := ![9122, -2022, -380, 736, 1258, 1286, -878, -2022, -380, 736, 1258, 1286]

/-- Interpret the printed figures literally, before any correction. -/
def decimal (a : Z → ℤ) : Column := fun i => (a i:ℝ) / 10000

theorem sums : ∑ i, (printed₁ i)^2 = 100000958 ∧ ∑ i, (printed₂ i)^2 = 100003648 := by
  decide +kernel

theorem column_norm (a : Z → ℤ) :
    ∑ i, ‖gate (decimal a) i 0‖ ^ 2 = ((∑ i, (a i)^2 : ℤ):ℝ) / 100000000 := by
  rw [Int.cast_sum, sum_div]
  apply sum_congr rfl
  intro i _
  rw [first_column, decimal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

theorem normalized (f : Column) (h : gate f ∈ Matrix.unitaryGroup Z ℂ) :
    ∑ i, ‖gate f i 0‖^2 = 1 := by
  have hh := normalized_applyGate h (normalized_ket (0:Z))
  have he : ApplyGate (gate f) (Ket (0:Z)) = fun i => gate f i 0 := by
    ext i : 1
    simp [ApplyGate, Matrix.mulVec, dotProduct, Ket]
  rw [he] at hh
  exact hh

/-- Literal decimal entries do not give exact unitary gates. -/
theorem printed_not_unitary :
    gate (decimal printed₁) ∉ Matrix.unitaryGroup Z ℂ ∧
    gate (decimal printed₂) ∉ Matrix.unitaryGroup Z ℂ := by
  constructor
  · intro h
    have he := normalized _ h
    rw [column_norm, sums.1] at he
    norm_num at he
  · intro h
    have he := normalized _ h
    rw [column_norm, sums.2] at he
    norm_num at he

end Qatlib.Papers.OrderedInsert99.MainResults.Six
