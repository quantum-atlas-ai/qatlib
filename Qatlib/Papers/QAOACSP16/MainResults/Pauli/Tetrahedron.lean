/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli
public import Qatlib.Papers.QAOACSP16.PredicateFour.CSPFamily.SourceCSPFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The four pure qubit states used in Section 4.4

For signs a,b the Bloch coordinates are (a,ab,b)/√3.
Thus at a single site the I,X,Y,Z expectations have the four
distinct characters of the two classical bits.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Pauli

open Matrix Qatlib.Foundations.PureStateMath.QubitPauli PredicateFour.CSPFamily

/-- Magnitude common to the three nonidentity expectations. -/
def radius := 1 / Real.sqrt 3

/-- Square of the attenuation of one occupied Pauli site. -/
theorem radius_sq : radius ^ 2 = 1/3 := by
  rw [radius,div_pow,Real.sq_sqrt (by norm_num),one_pow]

/-- The local attenuation is strictly between zero and one. -/
theorem radius_pos : 0 < radius ∧ radius < 1 := by
  have h : 0 < radius := by unfold radius;positivity
  exact ⟨h,by nlinarith [radius_sq]⟩

/-- Real and positive first component of the ket. -/
def upper (b : Bool) := Real.sqrt ((1 + sgn b * radius)/2)

/-- Second component, with the relative phase giving the Y expectation. -/
def lower (a b : Bool) : ℂ :=
  (↑(sgn a * radius) + Complex.I * ↑(sgn a * sgn b * radius)) / (2 * ↑(upper b))

/-- The four single-qubit choices. -/
def ket (a b : Bool) : Fin 2 → ℂ := ![↑(upper b), lower a b]

variable (a b : Bool)

private theorem upper_pos : 0 < (1 + sgn b * radius) / 2 := by
  cases b <;> norm_num [sgn] <;> linarith [radius_pos.1,radius_pos.2]

private theorem upper_sq : (↑(upper b) : ℂ) ^ 2 = (1 + ↑(sgn b) * ↑radius) / 2 := by
  rw [← Complex.ofReal_pow,upper,Real.sq_sqrt (upper_pos b).le]
  push_cast
  rfl

private theorem cross :
    ↑(upper b) * lower a b =
      (↑(sgn a * radius) + Complex.I * ↑(sgn a * sgn b * radius)) / 2 := by
  have hu : 0 < upper b := Real.sqrt_pos.mpr (upper_pos b)
  have hh : (↑(upper b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  unfold lower
  field_simp

private theorem cross_star :
    star (lower a b) * ↑(upper b) =
      (↑(sgn a * radius) - Complex.I * ↑(sgn a * sgn b * radius)) / 2 := by
  have h := congrArg star (cross a b)
  simp only [Complex.star_def,map_mul,map_div₀,map_add,Complex.conj_ofReal,Complex.conj_I,
    map_ofNat,neg_mul,← sub_eq_add_neg] at h
  rwa [mul_comm]

private theorem lower_sq :
    star (lower a b) * lower a b = (1 - ↑(sgn b) * ↑radius) / 2 := by
  have hu : 0 < upper b := Real.sqrt_pos.mpr (upper_pos b)
  have hh : (↑(upper b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  apply mul_right_cancel₀ (pow_ne_zero 2 hh)
  rw [show star (lower a b) * lower a b * (↑(upper b) : ℂ)^2 =
    (star (lower a b) * ↑(upper b)) * (↑(upper b) * lower a b) by ring,
    cross,cross_star,upper_sq]
  have hsq : (↑radius : ℂ)^2 = 1/3 := by
    rw [← Complex.ofReal_pow,radius_sq]
    push_cast
    rfl
  cases a <;> cases b <;> norm_num [sgn] <;> ring_nf <;>
    rw [Complex.I_sq,hsq] <;> ring

/-- Unit norm, including the exact complex factors. -/
theorem ket_unit : star (ket a b) ⬝ᵥ ket a b = 1 := by
  rw [dotProduct,Fin.sum_univ_two]
  simp only [ket,Pi.star_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.star_def,Complex.conj_ofReal]
  rw [← sq,upper_sq,← Complex.star_def,lower_sq]
  ring

/-- X reads the first sign. -/
theorem ket_X : star (ket a b) ⬝ᵥ pauliX *ᵥ ket a b = ↑(sgn a * radius) := by
  simp [dotProduct,mulVec,Fin.sum_univ_two,pauliX,ket]
  rw [← Complex.star_def,cross,cross_star]
  push_cast
  ring

/-- Y reads the parity of the two signs. -/
theorem ket_Y : star (ket a b) ⬝ᵥ pauliY *ᵥ ket a b = ↑(sgn a * sgn b * radius) := by
  simp [dotProduct,mulVec,Fin.sum_univ_two,pauliY,ket]
  rw [← Complex.star_def,← Complex.ofReal_mul,← Complex.ofReal_mul]
  have h := cross a b
  have h' := cross_star a b
  linear_combination -Complex.I * h + Complex.I * h' - ↑(sgn a * sgn b * radius) * Complex.I_sq

/-- Z reads the second sign. -/
theorem ket_Z : star (ket a b) ⬝ᵥ pauliZ *ᵥ ket a b = ↑(sgn b * radius) := by
  simp [dotProduct,mulVec,Fin.sum_univ_two,pauliZ,ket]
  rw [← sq,upper_sq,← Complex.star_def,lower_sq]
  ring

end Qatlib.Papers.QAOACSP16.MainResults.Pauli
