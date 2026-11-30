/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eigenphase readout for quantum counting

[MoscaCounting1998], Sections 2–4 and Equations (9)–(13).
The marked/unmarked plane gives a conjugate eigenvalue pair. The count
readout uses the angle in radians, so an observed phase fraction is multiplied
by 2π. We prove the count-error bound given the angular accuracy and count
the controlled powers of the iterate for a binary phase register.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Qatlib.Papers.MoscaCount98

/-- The sine coefficient used by the iterate on the marked/unmarked plane. -/
noncomputable def countingCoupling (fraction : ℝ) : ℝ :=
  2 * Real.sqrt (fraction * (1 - fraction))

/-- The matrix of the iterate in the ordered basis of marked and unmarked uniform states. -/
noncomputable def countingPlane (fraction : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := ((1 - 2 * fraction : ℝ) : ℂ)
  let s := (countingCoupling fraction : ℂ)
  !![c, s; -s, c]

/-- The signed plane eigenvectors and eigenvalues in Equations (9) and (10). -/
theorem counting_plane_eigenpairs (fraction : ℝ) :
    let c := ((1 - 2 * fraction : ℝ) : ℂ)
    let phase := (countingCoupling fraction : ℂ) * Complex.I
    countingPlane fraction *ᵥ ![1, Complex.I] = (c + phase) • ![1, Complex.I] ∧
    countingPlane fraction *ᵥ ![1, -Complex.I] = (c - phase) • ![1, -Complex.I] := by
  dsimp only
  constructor <;> ext i <;> fin_cases i <;>
    simp [countingPlane, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, add_mul, sub_mul, mul_assoc]
  all_goals ring

/-- Equation (12), written in terms of the angle in radians. -/
noncomputable def countFromAngle (total angle : ℝ) : ℝ :=
  total * (1 - Real.cos angle) / 2

/-- The exact eigenangle returns the marked count. -/
theorem count_from_exact_angle (total marked angle : ℝ) (htotal : 0 < total)
    (hangle : Real.cos angle = 1 - 2 * marked / total) :
    countFromAngle total angle = marked := by
  rw [countFromAngle, hangle]
  field_simp
  ring

/-- The two conjugate phase fractions give the same count readout. -/
theorem count_from_conjugate_phase (total fraction : ℝ) :
    countFromAngle total (2 * Real.pi * (1 - fraction)) =
      countFromAngle total (2 * Real.pi * fraction) := by
  rw [countFromAngle, countFromAngle,
    show 2 * Real.pi * (1 - fraction) = -(2 * Real.pi * fraction) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_neg]

/-- A perturbed eigenangle gives the deterministic error estimate underlying Equation (13). -/
theorem count_error_from_angle (total marked angle error : ℝ) (htotal : 0 < total)
    (hangle : Real.cos angle = 1 - 2 * marked / total) :
    |countFromAngle total (angle + error) - marked| ≤
      |total - 2 * marked| / 4 * error ^ 2 +
        Real.sqrt (marked * (total - marked)) * |error| := by
  have hmarked := count_from_exact_angle total marked angle htotal hangle
  have hcos : total / 2 * Real.cos angle = (total - 2 * marked) / 2 := by
    rw [hangle]
    field_simp
  have hsq : (total / 2 * Real.sin angle) ^ 2 = marked * (total - marked) := by
    have htrig := Real.sin_sq_add_cos_sq angle
    rw [hangle] at htrig
    field_simp at htrig
    nlinarith only [htrig]
  have hs : |total / 2 * Real.sin angle| = Real.sqrt (marked * (total - marked)) := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  have hcerror : |1 - Real.cos error| ≤ error ^ 2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := error)]
  have hdecomp :
      countFromAngle total (angle + error) - marked =
        (total / 2 * Real.cos angle) * (1 - Real.cos error) +
          (total / 2 * Real.sin angle) * Real.sin error := by
    rw [← hmarked, countFromAngle, countFromAngle, Real.cos_add]
    ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (total / 2 * Real.cos angle), abs_mul (total / 2 * Real.sin angle),
    hcos, hs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ |total - 2 * marked| / 2 * (error ^ 2 / 2) +
        Real.sqrt (marked * (total - marked)) * |error| :=
      add_le_add (mul_le_mul_of_nonneg_left hcerror (by positivity))
        (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- Angular error at most 1/M gives the two terms of Equation (13). -/
theorem count_error_at_resolution (total marked angle error samples : ℝ) (htotal : 0 < total)
    (hsamples : 0 < samples) (hangle : Real.cos angle = 1 - 2 * marked / total)
    (herror : |error| ≤ 1 / samples) :
    |countFromAngle total (angle + error) - marked| ≤
      |total - 2 * marked| / (4 * samples ^ 2) +
        Real.sqrt (marked * (total - marked)) / samples := by
  refine (count_error_from_angle total marked angle error htotal hangle).trans ?_
  have hsq : error ^ 2 ≤ (1 / samples) ^ 2 := by
    rw [← sq_abs error]
    exact pow_le_pow_left₀ (abs_nonneg _) herror 2
  calc
    _ ≤ |total - 2 * marked| / 4 * (1 / samples) ^ 2 +
        Real.sqrt (marked * (total - marked)) * (1 / samples) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
        (mul_le_mul_of_nonneg_left herror (Real.sqrt_nonneg _))
    _ = _ := by field_simp [hsamples.ne']

/-- The sum of the lengths of the binary controlled powers of the counting iterate. -/
def countingControlledCalls (bits : ℕ) : ℕ :=
  ∑ position ∈ Finset.range bits, 2 ^ position

/-- Implementing each power by repeated iterate calls costs one less than the phase grid size. -/
theorem counting_controlled_calls (bits : ℕ) : countingControlledCalls bits + 1 = 2 ^ bits := by
  unfold countingControlledCalls
  induction bits with
  | zero => simp
  | succ bits ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

end Qatlib.Papers.MoscaCount98
