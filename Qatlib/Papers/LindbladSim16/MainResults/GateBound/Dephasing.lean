/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Strings
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Width-one lists of diagonal Pauli jumps

The Hamiltonian has a single zero coefficient. The jumps are normalized
by the reciprocal square root of the row count. The paper's Pauli size is
therefore exactly one.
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

/-- Normalization for a list of m unitaries. -/
def factor (m : ℕ) := (Real.sqrt m)⁻¹

theorem factor_nonneg (m : ℕ) : 0 ≤ factor m := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem factor_square (m : ℕ) : factor m ^ 2 = (m : ℝ)⁻¹ := by
  rw [factor,inv_pow,Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Lindblad specification made of width-one Pauli strings. -/
def input (s : Fin m → SignCube W) : Lists (dim W) m 1 where
  energy := ⟨fun _ => 0,fun _ => 1,fun _ => one_mem _⟩
  hermitian := by simp [Qatlib.Papers.RepeatedLind23.MainResults.Signal.Terms.op]
  jumps j := ⟨fun _ => factor m,fun _ => string (s j),fun _ => string_unitary _⟩

variable (s : Fin m → SignCube W)

theorem input_scale (hm : 0 < m) : (input s).scale = 1 := by
  simp [Lists.scale,Lists.h,Lists.v,Lists.c,coefficientMass,input,
    abs_of_nonneg (factor_nonneg m),factor_square,show (m:ℝ) ≠ 0 by positivity]

theorem input_ham : (input s).spec.ham = 0 := by
  simp [Lists.spec,input,Qatlib.Papers.RepeatedLind23.MainResults.Signal.Terms.op]

theorem input_jump (j : Fin m) :
    (input s).spec.jump j = (factor m : ℂ) • string (s j) := by
  simp [Lists.spec,input,Qatlib.Papers.RepeatedLind23.MainResults.Signal.Terms.op]

theorem jump_gram (hm : 0 < m) : gram (input s).spec.jump = 1 := by
  have he (j : Fin m) : (string (s j))ᴴ * string (s j) = 1 := (string_unitary _).1
  simp only [gram,input_jump,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,← Complex.ofReal_pow,factor_square,he,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    mul_inv_cancel₀ (by exact_mod_cast hm.ne'),one_smul]

theorem input_generator (hm : 0 < m) (X : Operator (dim W)) :
    (input s).spec.generator X = gain (input s).spec.jump X - X := by
  rw [Spec.generator_apply,Spec.drift_adjoint,Spec.drift,input_ham,jump_gram _ hm]
  simp only [smul_zero,zero_sub,Matrix.neg_mul,Matrix.mul_neg,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  module

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
