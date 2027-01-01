/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Line
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Frame
import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# A pair of pulses on an affine path

Split the left endpoint generator in the order cost then mixer, and
compare a single layer to the exact time-dependent propagator.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

open NormedSpace

variable (A B : E →L[ℂ] E) (τ : ℝ)

/-- The part of the generator assigned to a single observable. -/
def piece (s : ℝ) := (-Complex.I * (τ : ℂ)) • (s • A)

/-- One time slice, with the factor for the final Hamiltonian acting first. -/
def split (s h : ℝ) := exp (h • piece A τ (1-s)) * exp (h • piece B τ s)

omit [CompleteSpace E] in
/-- The two terms sum to the generator of the unsplit path. -/
theorem generator_eq (s : ℝ) :
    generator (line A B) τ s = piece A τ (1-s) + piece B τ s := by
  rw [generator,line,smul_add]
  rfl

private theorem factor_unitary (ha : IsSelfAdjoint A) (s h : ℝ) :
    exp (h • piece A τ s) ∈ unitary (E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (h • piece A τ s) = -(h • piece A τ s)
  simp only [piece,star_smul,star_trivial,star_mul,star_neg,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_I,neg_neg,show star A = A from ha]
  rw [mul_comm,neg_mul,neg_smul,smul_neg,neg_neg]

/-- Unitarity of a layer for arbitrary signed times. -/
theorem split_unitary {A B : E →L[ℂ] E} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (s h : ℝ) : split A B τ s h ∈ unitary (E →L[ℂ] E) :=
  mul_mem (factor_unitary A τ ha _ _) (factor_unitary B τ hb _ _)

/-- Difference between the evolution over a short interval and
one pulse pair applied to the exact input evolution at its left endpoint. -/
def defect (s h : ℝ) :=
  U (line A B) τ (s+h) - split A B τ s h * U (line A B) τ s

/-- Derivative of the one-step difference with respect to the slice length. -/
def rate (s h : ℝ) :=
  let L := piece A τ (1-s)
  let R := piece B τ s
  generator (line A B) τ (s+h) * U (line A B) τ (s+h) -
    (L * exp (h • L) * exp (h • R) + exp (h • L) * (R * exp (h • R))) *
      U (line A B) τ s

/-- The exact derivative of the single-step error. -/
theorem defect_derivative (s h : ℝ) : HasDerivAt (defect A B τ s) (rate A B τ s h) h := by
  have he := (derivative (smooth_line A B).continuous τ (s+h)).comp_const_add s h
  exact he.sub (((hasDerivAt_exp_smul_const' (piece A τ (1-s)) h).fun_mul
    (hasDerivAt_exp_smul_const' (piece B τ s) h)).mul_const (U (line A B) τ s))

/-- Both the defect and its first derivative vanish at zero slice length. -/
theorem defect_zero (s : ℝ) : defect A B τ s 0 = 0 ∧ rate A B τ s 0 = 0 := by
  simp [defect,rate,split,generator_eq]

/-- Joint continuity permits one common step size throughout the schedule. -/
theorem rate_continuous : Continuous (fun p : ℝ × ℝ => rate A B τ p.1 p.2) := by
  have hc := (smooth_line A B).continuous
  have hu := continuous_U hc τ
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have he : Continuous (exp : (E →L[ℂ] E) → _) := exp_continuous
  unfold rate generator piece
  fun_prop

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
