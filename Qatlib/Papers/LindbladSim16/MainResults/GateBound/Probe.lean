/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Dephasing
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Matrix units as dephasing probes

Each computational coherence with the all-zero basis vector is an exact
eigenmode of the generator. This directly identifies the exponential
attenuation observed at time one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

/-- The coherence |x⟩⟨0| with the all-zero basis state. -/
def probe (x : Finset W) : Operator (dim W) :=
  Matrix.single (basis W x) (basis W ∅) 1

theorem probe_pos (x : Finset W) : 0 < (probe x).traceNorm := by
  refine lt_of_le_of_ne (Matrix.traceNorm_nonneg _) fun he => ?_
  have hz := (Matrix.traceNorm_zero_iff _).mp he.symm
  have h := congrArg (fun M : Operator (dim W) => M (basis W x) (basis W ∅)) hz
  simp [probe] at h

theorem conjugate_probe (s : SignCube W) (x : Finset W) :
    string s * probe x * (string s)ᴴ = (character x s : ℂ) • probe x := by
  rw [string_hermitian]
  ext i j
  rw [string,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i = basis W x
  · by_cases hj : j = basis W ∅
    · subst i; subst j
      simp [probe,character]
    · simp [probe,Ne.symm hj]
  · simp [probe,Ne.symm hi]

/-- Mean sign of a Pauli list on the selected computational basis vector. -/
def bias (s : Fin m → SignCube W) (x : Finset W) :=
  (∑ j, character x (s j)) / m

variable (s : Fin m → SignCube W)

theorem gain_probe (x : Finset W) :
    gain (input s).spec.jump (probe x) = (bias s x : ℂ) • probe x := by
  rw [gain_apply]
  simp only [input_jump,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,conjugate_probe,← Finset.sum_smul,
    ← Finset.mul_sum,bias,div_eq_inv_mul]
  rw [← mul_assoc,← sq,← Complex.ofReal_pow,factor_square,Complex.ofReal_mul,Complex.ofReal_sum]

theorem probe_mode (hm : 0 < m) (x : Finset W) :
    lindbladApply (input s).spec.model (probe x) =
      ((bias s x - 1 : ℝ) : ℂ) • probe x := by
  change (input s).spec.generator (probe x) = _
  rw [input_generator _ hm,gain_probe,Complex.ofReal_sub,Complex.ofReal_one,
    sub_smul,one_smul]

theorem probe_flow (hm : 0 < m) (x : Finset W) :
    (input s).spec.flow 1 zero_le_one (probe x) =
      (Real.exp (bias s x - 1) : ℂ) • probe x := by
  have he := lindbladSemigroup_eigenmode _ _ _ (probe_mode s hm x) 1
  rw [Complex.ofReal_one,one_mul,← Complex.ofReal_exp] at he
  exact he

omit [Fintype W] in
theorem bias_lower (hm : 0 < m) (x : Finset W) : -1 ≤ bias s x := by
  rw [bias,le_div_iff₀ (by positivity)]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    (neg_le_abs (character x (s j))))
  simp only [character_abs,Finset.sum_neg_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith only [he]

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
