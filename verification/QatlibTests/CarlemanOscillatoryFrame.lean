/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CarlemanSim26.MainResults.SpectralSeparation
import Qatlib.Papers.CarlemanSim26.MainResults.OscillatoryFrame
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consumer tests for spectral gaps and rotating frames

The tests use distinct complex eigenvalues, a nonzero frequency and a nonlinear
scalar ODE with a nonconstant solution. The tensor error is tested on a
two-dimensional state at tensor level two.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.CarlemanSim26.MainResults
open scoped BigOperators Matrix

namespace QatlibTests.CarlemanOscillatoryFrame

/-- A boundary eigenvalue and a damped eigenvalue with opposite imaginary parts. -/
private def spectrum : Fin 2 → ℂ := ![Complex.I, -2 - Complex.I]

/-- Real and imaginary parts determine both multiplicities in a putative resonance. -/
private theorem spectrum_nonresonant : IsNonresonant spectrum := by
  intro i a ha he
  rw [Fin.sum_univ_two] at ha he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  fin_cases i <;>
    norm_num [spectrum, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im] at hr hi
  · have hi' : (a 0 : ℝ) = 1 := by simpa [hr] using hi.symm
    have h1 : a 0 = 1 := by exact_mod_cast hi'
    omega
  · have hi' : -1 = (a 0 : ℝ) - 1 := by simpa [hr, sub_eq_add_neg] using hi
    have h0 : a 0 = 0 := by exact_mod_cast (show (a 0 : ℝ) = 0 by linarith only [hi'])
    omega

/-- The uniform Poincaré gap applies to the two-dimensional spectrum. -/
example : ∃ δ : ℝ, 0 < δ ∧ IsDeltaNonresonant spectrum δ := by
  apply (exists_delta_nonresonant_iff spectrum).2
  refine ⟨spectrum_nonresonant, ?_⟩
  intro w hw _ he
  rw [Fin.sum_univ_two] at hw he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  norm_num [spectrum, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im] at hr hi
  linarith

/-- Both singleton spectral sets share a positive gap. -/
example : ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))),
    ∀ (i : S) (a : S → ℕ), 2 ≤ ∑ j, a j →
      δ * (((∑ j, a j : ℕ) : ℝ) - 1) ≤ ‖spectrum i - ∑ j, (a j : ℂ) * spectrum j‖ := by
  apply exists_common_delta_nonresonant spectrum _ _ spectrum_nonresonant
  · intro i
    fin_cases i <;> norm_num [spectrum, Complex.sub_re]
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    right
    simp [spectrum]
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    left
    norm_num [spectrum, Complex.sub_re]

/-- A frequency of four separates the shifted spectrum by a unit gap. -/
example : IsDeltaNonresonant (fun i => spectrum i + 4 * Complex.I) 1 := by
  have h := delta_nonresonant_imaginary_shift (lam := spectrum) (ω := 4) (by norm_num) (by
    intro i
    fin_cases i <;> norm_num [spectrum, Complex.sub_im])
  norm_num at h ⊢
  exact h

/-- A positive-frequency rotation turns a nonlinear scalar trajectory into a
nonzero equilibrium of the autonomous system. -/
example : IsQuadraticSolution 0 (-1 : CMat 1 1) (fun _ _ => 1) (fun _ _ => 1) := by
  let x : ℝ → CVec 1 := fun t _ => Complex.exp (-(t : ℂ) * Complex.I)
  let F₁ : CMat 1 1 := (-1 - Complex.I) • 1
  let F₂ : F2Mat 1 := fun _ _ => 1
  have hx (t : ℝ) : HasDerivAt x
      (F₁.mulVec (x t) + Complex.exp ((1 * t : ℝ) * Complex.I) • F₂.mulVec (tensorPow2 (x t))) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hreal : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
      simpa only [one_smul, RCLike.real_smul_eq_coe_mul, mul_one] using!
        (hasDerivAt_id' (x := t)).smul_const (1 : ℂ)
    have h := (hreal.neg.mul_const Complex.I).cexp
    have hphase : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]
    convert h using 1
    simp only [F₁, F₂, x, tensorPow2, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec,
      dotProduct, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.mul_one, one_nsmul, Pi.neg_apply]
    rw [← mul_assoc, hphase, one_mul]
    ring
  have h := (oscillatory_to_autonomous 1 F₁ F₂ x hx).2
  have hz : (fun t : ℝ => Complex.exp ((1 * t : ℝ) * Complex.I) • x t) = fun _ _ => 1 := by
    funext t i
    simp only [x, one_mul, Pi.smul_apply, smul_eq_mul, ← Complex.exp_add, ← add_mul,
      add_neg_cancel, zero_mul, Complex.exp_zero]
  have hmatrix : F₁ + (((1 : ℝ) : ℂ) * Complex.I) • (1 : CMat 1 1) = -1 := by
    simp only [F₁, Complex.ofReal_one, one_mul, ← add_smul, sub_add_cancel, neg_smul, one_smul]
  simpa only [hz, hmatrix] using h

/-- Two unequal tensor states retain their Euclidean error under a nontrivial phase. -/
example :
    ‖WithLp.toLp 2 (tensorPow 2 (![1, 2] : CVec 2) -
      Complex.exp ((-(2 : ℝ) * 1 : ℝ) * Complex.I) • (fun _ => 1))‖ =
    ‖WithLp.toLp 2 (tensorPow 2 (Complex.exp ((1 : ℝ) * Complex.I) • (![1, 2] : CVec 2)) -
      (fun _ => 1))‖ :=
  euclidean_tensor_error_eq_rotated ![1, 2] 2 (fun _ => 1) 1

#print axioms exists_delta_nonresonant_iff
#print axioms exists_common_delta_nonresonant
#print axioms delta_nonresonant_imaginary_shift
#print axioms oscillatory_to_autonomous
#print axioms euclidean_tensor_error_eq_rotated

end QatlibTests.CarlemanOscillatoryFrame
