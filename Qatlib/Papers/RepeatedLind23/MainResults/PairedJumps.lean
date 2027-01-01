/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalGenerator
public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentGenerator

@[expose] public section

/-!
# Opposite imaginary shifts at two thermal labels

The two ordinary reservoir populations are both 3/4. The shifts cancel
in the matched generator, even though neither collision is unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Paired

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Papers.Dissipative15.Truncation

/-- A Pauli jump plus an imaginary multiple of the identity. -/
def shifted (a : ℝ) := pauliZ + (2 * (a : ℂ) * Complex.I) • (1 : Operator 2)

/-- Both labels contribute half the same dephasing rate. -/
def matrix (a : ℝ) := (Real.sqrt (1/2) : ℂ) • shifted a

/-- Opposite shifts on a fixed two-label bath. -/
def list (a : ℝ) (i : Fin 2) := if i = 0 then matrix a else matrix (-a)

theorem shifted_adjoint (a : ℝ) : (shifted a)ᴴ = shifted (-a) := by
  rw [shifted, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, QubitPauli.pauliZ_conjTranspose, shifted]
  simp

theorem shifted_dissipator (a : ℝ) (X : Operator 2) :
    lindbladTerm (shifted a) X = lindbladMap generator X +
      (2 * (a : ℂ) * Complex.I) • (X * pauliZ - pauliZ * X) := by
  rw [dephase, lindbladTerm, shifted_adjoint]
  simp only [shifted, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, pauliZ_sq, Complex.ofReal_neg]
  module

theorem noise (a : ℝ) (X : Operator 2) :
    Thermal.noise (matrix a) (3 / 4) X = (1 / 2 : ℂ) • lindbladMap generator X +
      ((a : ℂ) * Complex.I / 2) • (X * pauliZ - pauliZ * X) := by
  have hs : star (Real.sqrt (1/2) : ℂ) * (Real.sqrt (1/2) : ℂ) = 1/2 := by
    rw [show star (Real.sqrt (1/2) : ℂ) = (Real.sqrt (1/2) : ℂ) by simp, ← sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Thermal.noise_formula, matrix, Matrix.conjTranspose_smul, shifted_adjoint,
    show star (Real.sqrt (1/2) : ℂ) = (Real.sqrt (1/2) : ℂ) by simp,
    Thermal.jump_scale,Thermal.jump_scale,hs,shifted_dissipator,shifted_dissipator]
  push_cast
  module

/-- The same GKSL generator works for every shift magnitude. -/
theorem matched (a : ℝ) : Thermal.Matches generator (list a) (fun _ => 3/4) := by
  intro X
  rw [Fin.sum_univ_two,show list a 0 = matrix a by simp [list],
    show list a 1 = matrix (-a) by simp [list],noise,noise,
    show generator.ham = 0 by rfl]
  simp only [Thermal.drift,RIBudgets.commutator,Matrix.zero_mul,Matrix.mul_zero,sub_zero,
    smul_zero,Complex.ofReal_neg]
  module

end Qatlib.Papers.RepeatedLind23.MainResults.Paired
