/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Eigenphase labels in the amplification plane

[KayeLaflammeMosca2007], §8.3 p. 171, Eqs. (8.3.7)–(8.3.10). In the ordered
(bad, good) basis the amplification operator rotates by 2θ. Writing
both eigenvectors with a real first coordinate fixes the phase convention
and determines the signs of their decomposition coefficients.
-/

@[expose] public section

namespace Qatlib.Papers.KayeLafMos07

open Matrix Complex
open scoped Matrix

/-- Rotation through angle r in the ordered bad-good basis. -/
noncomputable def planeRotation (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos r : ℂ), -(Real.sin r : ℂ); (Real.sin r : ℂ), (Real.cos r : ℂ)]

private theorem negative_euler (r : ℝ) :
    exp ((-r : ℂ) * I) = cos (r : ℂ) - sin (r : ℂ) * I := by
  rw [exp_mul_I, cos_neg, sin_neg]
  ring

/-- The two eigenlines with first coordinate one have opposite phases.
In particular the positive eigenphase has second coordinate −i. -/
theorem plane_eigen_signs (r : ℝ) :
    planeRotation r *ᵥ ![1, -I] = exp ((r : ℂ) * I) • ![1, -I] ∧
    planeRotation r *ᵥ ![1, I] = exp ((-r : ℂ) * I) • ![1, I] := by
  rw [negative_euler, exp_mul_I]
  constructor <;> ext j <;> fin_cases j <;>
    simp [planeRotation, mulVec, dotProduct, Fin.sum_univ_two,
      Complex.ofReal_sin, Complex.ofReal_cos] <;> ring_nf <;> simp [I_sq]

/-- The state coefficients cos θ and sin θ are reconstructed with
exp(+iθ)/2 and exp(−iθ)/2 multiplying the two unnormalized eigenvectors. -/
theorem opposite_coefficients (θ : ℝ) :
    (exp ((θ : ℂ) * I) / 2) • (![1, -I] : Fin 2 → ℂ) +
      (exp ((-θ : ℂ) * I) / 2) • ![1, I] = ![(Real.cos θ : ℂ), (Real.sin θ : ℂ)] := by
  rw [negative_euler, exp_mul_I]
  ext j
  fin_cases j <;> simp [Complex.ofReal_sin, Complex.ofReal_cos] <;>
    ring_nf
  simp [I_sq]

/-- At θ=π/4 the printed R(θ) cannot equal the rotation by 2θ used by the
amplification iterate; their bad-to-bad entries already differ. -/
theorem printed_rotation_differs :
    planeRotation (Real.pi / 4) ≠ planeRotation (2 * (Real.pi / 4)) := by
  intro heq
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) heq
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring] at h
  simp [planeRotation, Real.cos_pi_div_four, Real.cos_pi_div_two] at h

end Qatlib.Papers.KayeLafMos07
