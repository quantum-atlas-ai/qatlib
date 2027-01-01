/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Interior
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An angle pair attaining the candidate score

A solution of the scalar equation gives an actual real mixer and an
actual real phase. The signs of the trigonometric and polynomial factors
are checked so squaring does not introduce a spurious maximizer.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Real
namespace Shape

variable (F : Shape)

/-- Mixer angle from the stationary slope, in the first quadrant. -/
def mixer (z : ℝ) := Real.arcsin (Real.sqrt (F.X z)) / 2

/-- Positive phase from the stationary slope. -/
def phase (z : ℝ) := Real.sqrt (F.T z) / 2

/-- Candidate limiting coefficient in the original normalization. -/
def optimum (z : ℝ) := Real.sqrt (F.peak z / (2 * F.q))

namespace Root

variable {F} {z : ℝ} (r : F.Root z)
include r

/-- The extracted phase has exactly the required damping parameter. -/
theorem damping : 4 * F.phase z ^ 2 = F.T z := by
  rw [phase,div_pow,Real.sq_sqrt r.T_pos.le]
  ring

variable (h : F.Valid)
include h

/-- The extracted mixer has the prescribed sine and cosine. -/
theorem mixer_values :
    Real.sin (2 * F.mixer z) = Real.sqrt (F.X z) ∧
      Real.cos (2 * F.mixer z) = Real.sqrt (F.Y z) := by
  have hx := r.X_pos
  have hx' : F.X z ≤ 1 := by linarith only [r.Y_pos h,F.probabilities z]
  rw [mixer,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_arcsin,Real.sq_sqrt hx.le]
  exact ⟨Real.sin_arcsin (by linarith [Real.sqrt_nonneg (F.X z)])
    (Real.sqrt_le_one.mpr hx'),rfl⟩

/-- The polynomial chart applies at the extracted angles. -/
theorem ratio :
    (phasor (F.mixer z) (F.phase z)).im^2 =
      z * (phasor (F.mixer z) (F.phase z)).re^2 := by
  rw [imag_sq,(coordinates _ _).1,r.damping,(r.mixer_values h).1,(r.mixer_values h).2,
    Real.sq_sqrt r.X_pos.le,Real.sq_sqrt (r.Y_pos h).le,r.slope]

/-- The coefficient at the constructed angles has the positive sign. -/
theorem response_nonneg : 0 ≤ F.value (F.mixer z) (F.phase z) := by
  rw [value,response,h.formula _ z (r.ratio h),(coordinates _ _).1,(coordinates _ _).2,
    (r.mixer_values h).1,(r.mixer_values h).2]
  have hp := r.poly
  unfold phase decay
  positivity

/-- The original coefficient attains the predicted value. -/
theorem attained : F.value (F.mixer z) (F.phase z) = F.optimum z := by
  have ha := F.model_eq h (F.mixer z) (F.phase z) z (by
    rw [r.damping,(r.mixer_values h).1,(r.mixer_values h).2,Real.sq_sqrt r.X_pos.le,
      Real.sq_sqrt (r.Y_pos h).le,r.slope])
  rw [r.damping,(r.mixer_values h).1,(r.mixer_values h).2,Real.sq_sqrt r.X_pos.le,
    Real.sq_sqrt (r.Y_pos h).le,r.peak_eq] at ha
  have hq := F.q_pos
  rw [optimum,← ha,mul_div_cancel_left₀ _ (by positivity),Real.sqrt_sq (r.response_nonneg h)]

end Root
end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
