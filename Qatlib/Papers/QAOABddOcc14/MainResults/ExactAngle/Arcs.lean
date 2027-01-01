/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Size
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Codes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Orientation and the closed phase interval

The change of variable sends the absolute phase to its cosine. Inverse
cosine on the allowed subinterval recovers its magnitude, and the sign
test on the wave polynomial chooses the correct branch.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open GridBound (width)
open Selection Real Set

variable {n D : ℕ} {A : E3Instance n}

/-- The lower cosine bound of the closed search interval. -/
def endpoint (D : ℕ) := cos (width D)

/-- A real phase in the sign convention of the paper's local expansion. -/
def branch (b : Bool) (x : ℝ) := if b then -arccos x else arccos x

/-- The printed interval lies strictly inside the first cosine quadrant. -/
theorem width_bounds (hd : 0 < D) : 0 ≤ width D ∧ width D ≤ π / 2 := by
  have hs : 1 ≤ sqrt D := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ D from hd))
  have hw : width D ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨by unfold width; positivity, hw.trans (by linarith [Real.two_le_pi])⟩

/-- Every allowed phase has a feasible cosine coordinate. -/
theorem in_interval (hd : 0 < D) {γ : ℝ} (hg : |γ| ≤ width D) :
    cos γ ∈ Icc (0 : ℝ) 1 ∧ endpoint D ≤ cos γ := by
  obtain ⟨hw,hp⟩ := width_bounds hd
  have hc : 0 ≤ cos (width D) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hp
  have he : cos (width D) ≤ cos γ := by
    conv_rhs => rw [← cos_abs]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hg
  exact ⟨⟨hc.trans he, cos_le_one _⟩,he⟩

/-- Both inverse branches lie in the allowed phase interval. -/
theorem branch_bound (hd : 0 < D) (b : Bool) {x : ℝ} (hx : endpoint D ≤ x) :
    |branch b x| ≤ width D := by
  have h := arccos_le_arccos hx
  obtain ⟨hw,hp⟩ := width_bounds hd
  rw [endpoint, arccos_cos hw (by linarith)] at h
  cases b <;> simpa [branch, abs_of_nonneg (arccos_nonneg x)] using h

/-- Cosine discards precisely the orientation bit. -/
theorem branch_cos (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cos (branch b x) = x := by
  cases b <;> simp [branch,cos_arccos (show -1 ≤ x by linarith [hx.1]) hx.2]

/-- The orientation bit makes the physical gain nonnegative. -/
theorem branch_nonneg (hb : A.BoundedOccurrence D) {b : Bool} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ho : oriented b ((toReal (wave D A)).eval x)) :
    0 ≤ value A (branch b x) := by
  apply nonneg_of_mul_nonneg_right _ (scale_pos D)
  rw [← wave_eval hb, branch_cos b hx]
  have hs := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg x) (arccos_le_pi x)
  cases b with
  | false => exact mul_nonneg ho hs
  | true =>
    rw [branch, ite_eq_left rfl, sin_neg]
    exact mul_nonneg_of_nonpos_of_nonpos ho (neg_nonpos.mpr hs)

/-- Any accepted code gives the true maximum of the physical expectation,
with the phase reversal of (7) applied once. -/
theorem best_branch (hb : A.BoundedOccurrence D) (hd : 0 < D) {b : Bool} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hlo : endpoint D ≤ x)
    (ho : oriented b ((toReal (wave D A)).eval x))
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, endpoint D ≤ y →
      (toReal (square D A)).eval y ≤ (toReal (square D A)).eval x) :
    |branch b x| ≤ width D ∧ ∀ γ : ℝ, |γ| ≤ width D →
      qaoaExp A (-γ) (π/4) ≤ qaoaExp A (-branch b x) (π/4) := by
  refine ⟨branch_bound hd b hlo, fun γ hg => ?_⟩
  obtain ⟨hy,he⟩ := in_interval hd hg
  have h := hm (cos γ) hy he
  rw [square_eval hb, ← branch_cos b hx, square_eval hb] at h
  have hr := mul_nonneg (scale_pos D).le (branch_nonneg hb hx ho)
  change value A γ ≤ value A (branch b x)
  apply le_of_mul_le_mul_left _ (scale_pos D)
  nlinarith

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
