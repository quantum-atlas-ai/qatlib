/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.WongMultimark16.Search
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-size error of the leading-block crossing rate

[WongMultimark2016], Appendices A.1 and A.2, equates the eigenvalues of two
leading Hamiltonian blocks and then expands the critical rate. We give finite-size
bounds on the error of both the first- and second-order approximations. Here the
weight is the number of marks in one clique in A.1 and one in the bridge case A.2.
The comparison concerns the crossing of these blocks. The full Hamiltonian also
contains terms discarded in forming the blocks.
-/

public section

namespace Qatlib.Papers.WongMultimark16

open Qatlib.Papers.WongMultimark16

/-- The leading-block rate satisfies a scalar quadratic, so its square gives the
exact error when the crossing is replaced by its leading inverse-size term. -/
theorem first_stage_rate_error (size weight : ℝ) (hs : 0 < size) (hw : 0 ≤ weight) :
    (weight + 1) / size - firstStageRate size weight = (firstStageRate size weight) ^ 2 := by
  have h := background_eigenvalue_equation size weight hs hw
  unfold firstStageRate
  field_simp
  nlinarith

/-- At sizes at least weight+1 the leading-term error is between one quarter
and one times the square of that leading term. -/
theorem first_stage_error_bounds (size weight : ℝ) (hw : 0 ≤ weight)
    (hsize : weight + 1 ≤ size) :
    let leading := (weight + 1) / size
    leading ^ 2 / 4 ≤ leading - firstStageRate size weight ∧
      leading - firstStageRate size weight ≤ leading ^ 2 := by
  have hs : 0 < size := by linarith
  have hr : 0 ≤ firstStageRate size weight :=
    div_nonneg (sub_nonneg.mpr (size_lt_background_eigenvalue size weight hs hw).le) hs.le
  have he := first_stage_rate_error size weight hs hw
  have hle : firstStageRate size weight ≤ (weight + 1) / size := by
    nlinarith [sq_nonneg (firstStageRate size weight)]
  have hone : (weight + 1) / size ≤ 1 := (div_le_one hs).mpr hsize
  have hb := mul_nonneg hr (sub_nonneg.mpr (hle.trans hone))
  dsimp only
  constructor
  · nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (weight + 1) / size)
      (by positivity : 0 ≤ 2 * firstStageRate size weight) |>.mpr (by nlinarith)]
  · nlinarith [sq_le_sq₀ hr (by positivity : 0 ≤ (weight + 1) / size) |>.mpr hle]

/-- Including the negative quadratic correction gives an overestimate of the
magnitude of the leading-term error, with an explicit cubic remainder. -/
theorem corrected_rate_remainder (size weight : ℝ) (hs : 0 < size) (hw : 0 ≤ weight) :
    let leading := (weight + 1) / size
    let crossing := firstStageRate size weight
    0 ≤ crossing - (leading - leading ^ 2) ∧
      crossing - (leading - leading ^ 2) ≤ 2 * leading ^ 3 := by
  let a := (weight + 1) / size
  let r := firstStageRate size weight
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr : 0 ≤ r :=
    div_nonneg (sub_nonneg.mpr (size_lt_background_eigenvalue size weight hs hw).le) hs.le
  have he : a - r = r ^ 2 := first_stage_rate_error size weight hs hw
  have hle : r ≤ a := by nlinarith [sq_nonneg r]
  have hsq := (sq_le_sq₀ hr ha).mpr hle
  have hf : r - (a - a ^ 2) = r ^ 2 * (a + r) := by
    rw [← he]
    nlinarith
  change 0 ≤ r - (a - a ^ 2) ∧ r - (a - a ^ 2) ≤ 2 * a ^ 3
  rw [hf]
  exact ⟨by positivity, by
    calc
      _ ≤ a ^ 2 * (a + a) := mul_le_mul hsq (add_le_add_right hle a) (by positivity) (by positivity)
      _ = _ := by ring⟩

end Qatlib.Papers.WongMultimark16
