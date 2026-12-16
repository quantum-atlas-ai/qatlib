/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
public import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge

@[expose] public section

/-!
# Analog search with two normalized states and real overlap

Existing declaration names are preserved for downstream use.
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AnalogDigital96.MainResults
open scoped BigOperators Matrix

namespace Qatlib.Papers.AnalogDigital96.MainResults.AnalogSearch

local notation "qInner" => Qatlib.Foundations.PureStateMath.Inner

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The analog search Hamiltonian given by `E` times the sum of the rank-one matrices associated
with `w` and `s`. -/
def analogHamiltonian (E : ℝ) (s w : QState I) : Matrix I I ℂ :=
  (E : ℂ) • (outerProduct w + outerProduct s)

omit [Fintype I] [DecidableEq I] in

/-- The analog search Hamiltonian is Hermitian for real energy `E` and arbitrary starting and
target vectors. -/
theorem analogHamiltonian_isHermitian (E : ℝ) (s w : QState I) :
    (analogHamiltonian E s w).IsHermitian := by
  unfold analogHamiltonian
  have hE : IsSelfAdjoint (E : ℂ) := by
    show star (E : ℂ) = (E : ℂ)
    rw [RCLike.star_def, Complex.conj_ofReal]
  exact Matrix.IsHermitian.smul ((outerProduct_isHermitian w).add
    (outerProduct_isHermitian s)) hE

omit [DecidableEq I] in
/-- For normalized `s` and `w` with real overlap `x`, the vector `s + w` satisfies the
eigenvalue relation with value `E * (1 + x)`. -/
theorem analogHamiltonian_eigen_plus (E x : ℝ) (s w : QState I)
    (hs : Normalized s) (hw : Normalized w) (hsw : qInner s w = (x : ℂ)) :
    analogHamiltonian E s w *ᵥ (s + w) = ((E * (1 + x) : ℝ) : ℂ) • (s + w) := by
  have hss : qInner s s = 1 := (normalized_iff_inner_self s).1 hs
  have hww : qInner w w = 1 := (normalized_iff_inner_self w).1 hw
  have hws : qInner w s = (x : ℂ) := by
    rw [← inner_conj_state, hsw, RCLike.star_def, Complex.conj_ofReal]
  unfold analogHamiltonian
  rw [Matrix.smul_mulVec, Matrix.add_mulVec,
    outerProduct_mulVec, outerProduct_mulVec,
    inner_add_state, inner_add_state, hws, hww, hss, hsw]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

omit [DecidableEq I] in
/-- For normalized `s` and `w` with real overlap `x`, the vector `s - w` satisfies the
eigenvalue relation with value `E * (1 - x)`. -/
theorem analogHamiltonian_eigen_minus (E x : ℝ) (s w : QState I)
    (hs : Normalized s) (hw : Normalized w) (hsw : qInner s w = (x : ℂ)) :
    analogHamiltonian E s w *ᵥ (s - w) = ((E * (1 - x) : ℝ) : ℂ) • (s - w) := by
  have hss : qInner s s = 1 := (normalized_iff_inner_self s).1 hs
  have hww : qInner w w = 1 := (normalized_iff_inner_self w).1 hw
  have hws : qInner w s = (x : ℂ) := by
    rw [← inner_conj_state, hsw, RCLike.star_def, Complex.conj_ofReal]
  unfold analogHamiltonian
  rw [Matrix.smul_mulVec, Matrix.add_mulVec,
    outerProduct_mulVec, outerProduct_mulVec,
    inner_sub_state, inner_sub_state, hws, hww, hss, hsw]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The half-weighted combination of the two spectral phases equals `exp(-I * t * E) * (x *
cos(E * x * t) - I * sin(E * x * t))`. -/
theorem phase_combination (E x t : ℝ) :
    (2⁻¹ : ℂ) * (Complex.exp ((-Complex.I * (t : ℂ)) * ((E * (1 + x) : ℝ) : ℂ)) *
        ((x : ℂ) + 1)) +
      (2⁻¹ : ℂ) * (Complex.exp ((-Complex.I * (t : ℂ)) * ((E * (1 - x) : ℝ) : ℂ)) *
        ((x : ℂ) - 1)) =
    Complex.exp ((-Complex.I * (t : ℂ)) * (E : ℂ)) *
      ((x : ℂ) * (Real.cos (E * x * t) : ℂ) - (Real.sin (E * x * t) : ℂ) * Complex.I) := by
  have ha : (-Complex.I * (t : ℂ)) * ((E * (1 + x) : ℝ) : ℂ) =
      (-Complex.I * (t : ℂ)) * (E : ℂ) + ((-(E * x * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hb : (-Complex.I * (t : ℂ)) * ((E * (1 - x) : ℝ) : ℂ) =
      (-Complex.I * (t : ℂ)) * (E : ℂ) + ((E * x * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [ha, hb, Complex.exp_add, Complex.exp_add, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- For normalized starting and target states with real overlap `x`, the evolved target
amplitude is `exp(-I * t * E) * (x * cos(E * x * t) - I * sin(E * x * t))`
[FarhiGutmann1998a]. -/
theorem analogEvolution_amplitude (E x t : ℝ) (s w : QState I)
    (hs : Normalized s) (hw : Normalized w) (hsw : qInner s w = (x : ℂ)) :
    qInner w (HamiltonianEvolution (analogHamiltonian E s w) t *ᵥ s) =
      Complex.exp ((-Complex.I * (t : ℂ)) * (E : ℂ)) *
        ((x : ℂ) * (Real.cos (E * x * t) : ℂ) - (Real.sin (E * x * t) : ℂ) * Complex.I) := by
  have hss : qInner s s = 1 := (normalized_iff_inner_self s).1 hs
  have hww : qInner w w = 1 := (normalized_iff_inner_self w).1 hw
  have hws : qInner w s = (x : ℂ) := by
    rw [← inner_conj_state, hsw, RCLike.star_def, Complex.conj_ofReal]
  have hs_eq : s = (2⁻¹ : ℂ) • (s + w) + (2⁻¹ : ℂ) • (s - w) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  set H : Matrix I I ℂ := analogHamiltonian E s w with hH
  have hplus : H *ᵥ (s + w) = ((E * (1 + x) : ℝ) : ℂ) • (s + w) := by
    rw [hH]; exact analogHamiltonian_eigen_plus E x s w hs hw hsw
  have hminus : H *ᵥ (s - w) = ((E * (1 - x) : ℝ) : ℂ) • (s - w) := by
    rw [hH]; exact analogHamiltonian_eigen_minus E x s w hs hw hsw
  have hmain : HamiltonianEvolution H t *ᵥ s =
      (2⁻¹ : ℂ) • (Complex.exp ((-Complex.I * (t : ℂ)) * ((E * (1 + x) : ℝ) : ℂ)) • (s + w)) +
        (2⁻¹ : ℂ) • (Complex.exp ((-Complex.I * (t : ℂ)) * ((E * (1 - x) : ℝ) : ℂ)) • (s - w)) := by
    nth_rewrite 1 [hs_eq]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hamiltonianEvolution_eigenvector H (s + w) (E * (1 + x)) t hplus,
      hamiltonianEvolution_eigenvector H (s - w) (E * (1 - x)) t hminus]
  rw [hmain]
  simp only [inner_add_state, inner_sub_state, inner_smul_state, hws, hww]
  exact phase_combination E x t

/-- For normalized states with real overlap `x`, the target probability at time `t` is `sin(E *
x * t)^2 + x^2 * cos(E * x * t)^2` [Farhi and Gutmann, Eq. 11][FarhiGutmann1998a]. -/
theorem analog_search_probability (E x t : ℝ) (s w : QState I)
    (hs : Normalized s) (hw : Normalized w) (hsw : qInner s w = (x : ℂ)) :
    ‖qInner w (HamiltonianEvolution (analogHamiltonian E s w) t *ᵥ s)‖ ^ 2 =
      Real.sin (E * x * t) ^ 2 + x ^ 2 * Real.cos (E * x * t) ^ 2 := by
  rw [analogEvolution_amplitude E x t s w hs hw hsw]
  have hexp : ‖Complex.exp ((-Complex.I * (t : ℂ)) * (E : ℂ))‖ = 1 := by
    rw [show (-Complex.I * (t : ℂ)) * (E : ℂ) = ((-(E * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hexp, one_mul]
  have hz : (x : ℂ) * (Real.cos (E * x * t) : ℂ) - (Real.sin (E * x * t) : ℂ) * Complex.I =
      ((x * Real.cos (E * x * t) : ℝ) : ℂ) + ((-Real.sin (E * x * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  ring

end Qatlib.Papers.AnalogDigital96.MainResults.AnalogSearch
