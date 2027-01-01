/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentModel

@[expose] public section

/-!
# The generator and a trace-norm witness for Eq. (16)

The matrix unit `|0⟩⟨1|` is an eigenoperator of the generator in Eq. (15)
with eigenvalue `−2`. It is an admissible test of the induced norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- One Hermitian jump with the remaining slots zero. -/
def generator : GKSL 2 where
  ham := 0
  hamHermitian := Matrix.isHermitian_zero
  jumps j := if j = 0 then pauliZ else 0

theorem dephase (X : Operator 2) :
    lindbladMap generator X = pauliZ * X * pauliZ - X := by
  change lindbladApply generator X = _
  unfold lindbladApply
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [generator, ite_true, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero,
      zero_add, QubitPauli.pauliZ_conjTranspose, pauliZ_sq, Matrix.one_mul,
      Matrix.mul_assoc X pauliZ pauliZ, Matrix.mul_one]
    module
  · intro j _ hj
    simp [generator, hj]

/-- Eq. (15) holds as an identity of maps on the full operator space. -/
theorem equation15 (X : Operator 2) :
    lindbladMap generator X =
      (-Complex.I) • (generator.ham * X - X * generator.ham) -
      (1 / 2 : ℂ) • (commutator coupling (commutator coupling (X ⊗ₖ bath))).traceRight := by
  rw [dephase, double_bracket]
  simp only [generator, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero]
  module

theorem lowering_left : pauliZ * lowering = lowering := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowering, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem lowering_right : lowering * pauliZ = -lowering := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowering, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

open scoped MatrixOrder in
theorem lowering_norm : lowering.traceNorm = 1 := by
  have hm : loweringᴴ * lowering * (loweringᴴ * lowering) = loweringᴴ * lowering := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowering, Matrix.mul_apply, Fin.sum_univ_two]
  have hp := Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self lowering)
  have he := CFC.sqrt_mul_self _ hp
  rw [hm] at he
  unfold Matrix.traceNorm
  rw [he]
  simp [lowering, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

theorem generator_lowering :
    lindbladMap generator lowering = (-2 : ℂ) • lowering := by
  rw [dephase, lowering_left, lowering_right]
  module

/-- The series of the public semigroup on an eigenoperator. -/
theorem flow_eigen {D : ℕ} {G : GKSL D} {X : Operator D} {z : ℂ}
    (hX : lindbladMap G X = z • X) (t : ℝ) :
    lindbladSemigroup G t X = Complex.exp (t * z) • X := by
  have he (k : ℕ) : (lindbladMap G)^[k] X = (z ^ k) • X := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hX, smul_smul, pow_succ]
  have hs := lindbladSemigroup_hasSum G t X
  rw [Complex.exp_eq_exp_ℂ]
  refine hs.unique ?_
  have hf := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * z)).smul_const X
  refine hf.congr_fun ?_
  intro k
  simp only [he, mul_pow, smul_smul, smul_eq_mul]
  congr 1
  ring

theorem flow_lowering (t : ℝ) :
    lindbladSemigroup generator t lowering = (↑(Real.exp (-2*t)) : ℂ) • lowering := by
  rw [flow_eigen generator_lowering, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, mul_comm (t : ℂ)]

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
