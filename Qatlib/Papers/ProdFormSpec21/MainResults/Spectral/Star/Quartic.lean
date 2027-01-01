/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Cosine
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive lower bound on the full interval of short pulses

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

open Real

/-- The second derivative uses only a² = 2. -/
theorem slope_deriv (ha : a^2 = 2) (x : ℝ) : HasDerivAt (slope a) (bend a x) x := by
  convert (((sin_deriv 2 x).neg).add ((sin_deriv a x).const_mul a)).sub
    ((((hasDerivAt_id' x).pow 3)).div_const 2) using 1
  · rfl
  unfold bend
  norm_num
  linear_combination -(cos (a*x))*ha

/-- Differentiate the curvature. -/
theorem bend_deriv (a x : ℝ) : HasDerivAt (bend a) (third a x) x := by
  convert (((cos_deriv 2 x).const_mul (-2)).add ((cos_deriv a x).const_mul 2)).sub
    ((((hasDerivAt_id' x).pow 2).const_mul 3).div_const 2) using 1
  · rfl
  unfold third
  norm_num
  ring

/-- The fourth derivative retains a nonnegative margin up to 1/4. -/
theorem third_deriv (ha : a^2 = 2) (x : ℝ) :
    HasDerivAt (third a) (8*cos (2*x)-4*cos (a*x)-3) x := by
  convert (((sin_deriv 2 x).const_mul 4).sub ((sin_deriv a x).const_mul (2*a))).sub
    ((hasDerivAt_id' x).const_mul 3) using 1
  · rfl
  norm_num
  linear_combination 2*cos (a*x)*ha

/-- On every short step the trace cosine exceeds the true cosine by
at least the stated quartic term. -/
theorem quartic (hx : x ∈ Set.Icc (0:ℝ) (1/4)) :
    x^4/8 ≤ (cos x)^2 - cos (Real.sqrt 2*x) := by
  let a := Real.sqrt 2
  have ha : a^2 = 2 := Real.sq_sqrt (by norm_num)
  have hf (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (1/4)) :
      0 ≤ 8*cos (2*y) - 4*cos (a*y) - 3 := by
    have ht := pow_le_pow_left₀ hy.1 hy.2 2
    nlinarith only [ht, Real.one_sub_sq_div_two_le_cos (x := 2*y), Real.cos_le_one (a*y)]
  have h₃ := positive_from_derivative (by simp [third]) (third_deriv ha) hf
  have h₂ := positive_from_derivative (by simp [bend]) (bend_deriv a) h₃
  have h₁ := positive_from_derivative (by simp [slope]) (slope_deriv ha) h₂
  have h₀ := positive_from_derivative (by simp [defect]) (defect_deriv a) h₁ x hx
  rw [defect, Real.cos_two_mul] at h₀
  dsimp [a] at h₀
  linarith only [h₀]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
