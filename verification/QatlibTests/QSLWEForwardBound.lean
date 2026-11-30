/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSLWEISIS25.ForwardBound
import Mathlib.Tactic.NormNum

/-!
# Fourier interference on two syndromes

The identity matrix over `ZMod 2` sends the two basis labels to distinct
syndromes. A normalized input with amplitudes `4/5` and `3/5` has positive
excluded Fourier mass `1/50`. The orthogonal error has unit norm and a
nonzero component on the accepted coordinate. The success test uses the
zero-ancilla branch mass at `p = 1/2`.
-/

open scoped BigOperators
open Finset
open Qatlib.Papers.QSLWEISIS25.MainResults Qatlib.Papers.QSLWEISIS25

namespace Tests.QSLWEForwardBound

private abbrev V := Vec 2 1

/-- The identity check matrix on the binary module. -/
private def A : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1

/-- A unit input with a larger amplitude on the zero coordinate. -/
private noncomputable def f (x : V) : ℂ := if x = 0 then 4 / 5 else 3 / 5

/-- The smaller positive Fourier amplitude of the binary input. -/
private noncomputable def r : ℂ := (sqrtVol 2 1)⁻¹ * (1 / 5)

/-- The phase-shifted orthogonal error with Fourier coefficients `-r` and `7r`. -/
private noncomputable def z (s x : V) : ℂ :=
  dotChar (A.mulVec x) s * (if x = 0 then -r else 7 * r)

/-- Only the zero coordinate is accepted. -/
private noncomputable def accepted : Finset V := {0}

/-- Sum a function on the one-dimensional binary module over its two vectors. -/
private theorem sum_binary {M : Type*} [AddCommMonoid M] (g : V → M) :
    (∑ x, g x) = g 0 + g 1 := by
  let e := (Equiv.funUnique (Fin 1) (ZMod 2)).trans (ZMod.finEquiv 2).toEquiv.symm
  rw [Fintype.sum_equiv e g (fun i => g (e.symm i)) (fun x => by simp),
    Fin.sum_univ_two]
  rfl

/-- The binary character at the pair of nonzero vectors equals minus one. -/
private theorem dot_char_one : dotChar (1 : V) (1 : V) = -1 := by
  rw [dotChar_apply, show dot (1 : V) 1 = (1 : ZMod 2) by simp [dot],
    ← Int.cast_one, ZMod.stdAddChar_coe]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

/-- The squared Euclidean norm of the untransformed input is one. -/
private theorem input_normalized : stateNormSq f = 1 := by
  rw [stateNormSq, sum_binary]
  have h : (1 : V) ≠ 0 := by decide
  norm_num [f, h, norm_div]

/-- The Fourier amplitudes have ratio seven to one in the two coordinates. -/
private theorem fourier_input (x : V) : fhat f x = if x = 0 then 7 * r else r := by
  have h : (1 : V) ≠ 0 := by decide
  have hx : x = 0 ∨ x = 1 := by
    revert x
    decide
  rcases hx with hx | hx <;> subst x
  · rw [fhat, dft, sum_binary]
    simp [f, h, r, dotChar_apply, dot]
    ring
  · rw [fhat, dft, sum_binary, dot_char_one]
    norm_num [f, h, r]

/-- The smaller Fourier amplitude has squared modulus one fiftieth. -/
private theorem small_mass : ‖r‖ ^ 2 = (1 : ℝ) / 50 := by
  have h : ‖(sqrtVol 2 1)‖ ^ 2 = 2 := by
    simp [sqrtVol, Real.sq_sqrt]
  rw [r, norm_mul, norm_inv, mul_pow, inv_pow, h]
  norm_num [norm_div]

/-- The accepted coordinate carries forty-nine fiftieths of the norm squared. -/
private theorem accepted_mass : ∑ x ∈ accepted, ‖fhat f x‖ ^ 2 = 1 - (1 : ℝ) / 50 := by
  norm_num [accepted, fourier_input, norm_mul, mul_pow, small_mass]

/-- Each error state has unit Euclidean norm and the Fourier phases preserve it. -/
private theorem error_normalized (s : V) : stateNormSq (z s) = 1 := by
  have h : (1 : V) ≠ 0 := by decide
  rw [stateNormSq, sum_binary]
  norm_num [z, h, dotChar_apply, ZMod.stdAddChar_apply, norm_mul, mul_pow, small_mass]

/-- The two signed products cancel for every secret. -/
private theorem error_orthogonal (s : V) : ∑ x, psiHat A f s x * star (z s x) = 0 := by
  have h : (1 : V) ≠ 0 := by decide
  have hphase (x : V) : dotChar (A.mulVec x) s * star (dotChar (A.mulVec x) s) = 1 := by
    have hn : ‖dotChar (A.mulVec x) s‖ = 1 := by
      rw [dotChar_apply, ZMod.stdAddChar_apply, Circle.norm_coe]
    simp only [Complex.star_def, Complex.mul_conj', hn, one_pow, Complex.ofReal_one]
  have hc (x : V) (u v : ℂ) :
      (dotChar (A.mulVec x) s * u) * star (dotChar (A.mulVec x) s * v) = u * star v := by
    rw [star_mul]
    calc
      _ = (dotChar (A.mulVec x) s * star (dotChar (A.mulVec x) s)) * (u * star v) := by ring
      _ = _ := by rw [hphase, one_mul]
  rw [sum_binary, psiHat_apply, psiHat_apply, fourier_input, fourier_input]
  simp only [z, h, eq_self, ite_true, ite_false, hc]
  simp only [star_neg, star_mul, star_ofNat]
  ring

/-- The concrete input still has squared norm one after the Fourier transform. -/
theorem binary_parseval : stateNormSq (dft f) = 1 :=
  (state_norm_sq_dft f).trans input_normalized

/-- The interference bound applies with positive Fourier tail and nonzero error. -/
theorem binary_interference (s : V) :
    ‖∑ x ∈ accepted, psiHat A f s x * star (z s x)‖ ≤ Real.sqrt (1 / 50) :=
  norm_fourier_interference_le A f accepted z (1 / 50) input_normalized accepted_mass
    (fun t => (error_normalized t).le) error_orthogonal s

/-- Squared branch mass measured on accepted coordinates of each syndrome. -/
private noncomputable def branchMass (y : V) : ℝ :=
  ∑ x ∈ accepted.filter (fun x => A.mulVec x = y),
    ‖((Real.sqrt (1 / 2) * Real.sqrt ((2 : ℝ) ^ 1) : ℝ) : ℂ) * fhat f x +
      ((Real.sqrt (1 - 1 / 2) / Real.sqrt ((2 : ℝ) ^ 1) : ℝ) : ℂ) *
        ∑ s, dotChar (-y) s * z s x‖ ^ 2

/-- The conditional success bound applies to actual squared measurement
amplitudes at a solver probability strictly between zero and one. -/
theorem binary_average_success :
    (1 / 2 : ℝ) * (1 - 1 / 50) - 2 * Real.sqrt (1 / 2 * (1 - 1 / 2) * (1 / 50)) ≤
      (∑ y, branchMass y) / (2 : ℝ) ^ 1 :=
  average_success_ge A f accepted z (1 / 2) (1 / 50) branchMass (by norm_num) (by norm_num)
    input_normalized accepted_mass (fun s => (error_normalized s).le) error_orthogonal
    (fun _ => le_rfl)

#print axioms state_norm_sq_dft
#print axioms norm_fourier_interference_le
#print axioms average_success_ge
#print axioms binary_parseval
#print axioms binary_interference
#print axioms binary_average_success

end Tests.QSLWEForwardBound
