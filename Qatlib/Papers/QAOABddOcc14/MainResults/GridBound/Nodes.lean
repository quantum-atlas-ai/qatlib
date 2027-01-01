/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Cosine angles and the two phase sign conventions in (40)–(44)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Polynomial Polynomial.Chebyshev

variable {k : ℕ} {P : ℝ[X]}

open Real (pi)
open Readout Expansion
variable {n D : ℕ}

/-- Half-width of the phase interval (38). -/
def width (D : ℕ) : ℝ := 1 / (10 * Real.sqrt D)

/-- The actual phase angles in Equation (40). -/
def angle (D k i : ℕ) := width D * node k i

/-- All the sampled angles lie in the symmetric interval (38). -/
theorem angle_bound (D k i : ℕ) : |angle D k i| ≤ width D := by
  have hw : 0 ≤ width D := by unfold width; positivity
  rw [angle,abs_mul,abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (abs_le.mpr node_mem_Icc)

/-- Both signs of a sample occur in the grid. -/
theorem opposite (D : ℕ) (hk : 0 < k) {i : ℕ} (hi : i ≤ k) :
    angle D k (k-i) = -angle D k i := by
  have hn : (k:ℝ) ≠ 0 := by positivity
  rw [angle,angle,node,node,Nat.cast_sub hi,show
    ((k:ℝ)-i)*pi/k = pi - i*pi/k by field_simp,Real.cos_pi_sub,mul_neg]

/-- The actual circuit expectation is odd in the phase at the specified
mixer angle. -/
theorem odd_phase (A : E3Instance n) (γ : ℝ) :
    qaoaExp A γ (pi/4) = -qaoaExp A (-γ) (pi/4) := by
  have h := physical A (-γ)
  rw [neg_neg] at h
  rw [h,physical]
  simp only [signal,neg_mul,Real.sin_neg,mul_neg,Finset.expect_neg_distrib,
    Finset.sum_neg_distrib]

/-- The grid makes the positive magnitude of an advantage attainable,
without defining an alternative mixer or adding an angle sample. -/
theorem choose_sign (A : E3Instance n) (hk : 0 < k) {i : ℕ} (hi : i ≤ k) (D : ℕ) :
    ∃ j ≤ k, qaoaExp A (angle D k j) (pi/4) = |qaoaExp A (-(angle D k i)) (pi/4)| := by
  rcases le_total 0 (qaoaExp A (-(angle D k i)) (pi/4)) with h|h
  · exact ⟨k-i,Nat.sub_le _ _,by rw [opposite _ hk hi,abs_of_nonneg h]⟩
  · exact ⟨i,hi,by rw [abs_of_nonpos h,odd_phase A (angle D k i)]⟩

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
