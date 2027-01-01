/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Coordinate
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Longitudinal and transverse operators under the product change
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Annealing WeightSector Finset Matrix Real

variable {n : ℕ} {d s : ℝ}

variable {p r : ℝ}

/-- Sum of the signed bits on the full hypercube. -/
def poles (n : ℕ) := diagonal (fun z : Bits n => (n:ℝ)-2*hammingWeight z)

/-- The diagonal label equals the sum of local observables. -/
theorem pole_sum (z : Bits n) : ∑ i, pole (z i) = (n:ℝ)-2*hammingWeight z := by
  simp only [pole,sum_sub_distrib,← mul_sum,Annealing.Barrier.active]
  simp

private theorem transverse_left (M : Matrix (Bits n) (Bits n) ℝ) (z y : Bits n) :
    (transverse n*M) z y = ∑ i, M (Annealing.flip i z) y :=
  transverse_apply (fun t => M t y) z

private theorem transverse_right (M : Matrix (Bits n) (Bits n) ℝ) (z y : Bits n) :
    (M*transverse n) z y = ∑ i, M z (Annealing.flip i y) := by
  have he : (transverse n)ᵀ = transverse n := by
    ext i j
    simpa using (transverse_symm n).apply i j
  change (M*transverse n)ᵀ y z = _
  rw [transpose_mul,he,transverse_left]
  rfl

/-- Rotation of the collective longitudinal observable, before reduction. -/
theorem rotate_Z (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1) (n : ℕ) :
    poles n*cube p n = cube p n*((-p) • poles n + r • transverse n) := by
  ext z y
  rw [poles,diagonal_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_diagonal,
    transverse_right,← pole_sum,← pole_sum,sum_mul,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  linarith only [coordinate_Z hp hr hc z y i]

/-- Rotation of the collective transverse observable, before reduction. -/
theorem rotate_X (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1) (n : ℕ) :
    transverse n*cube p n = cube p n*(r • poles n + p • transverse n) := by
  ext z y
  rw [transverse_left,poles,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_diagonal,
    transverse_right,← pole_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  linarith only [coordinate_X hp hr hc z y i]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
