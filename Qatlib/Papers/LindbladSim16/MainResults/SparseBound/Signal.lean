/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBound.Instance
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Constant separation at fixed normalized duration

The scalar background jumps vanish from the generator. Only the sign
of the hidden large diagonal entry matters on the coherence probe.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {m q : ℕ}

/-- One contribution to the dissipative generator in Eq. (4). -/
def term (M X : Operator 2) :=
  M*X*Mᴴ - (1/2 : ℂ) • (Mᴴ * M * X + X * (Mᴴ * M))

theorem generator_sum (S : Spec 2 m) (X : Operator 2) :
    S.generator X = (-Complex.I) • (S.ham * X - X * S.ham) + ∑ i, term (S.jump i) X := by
  rw [Spec.generator_apply,Spec.drift_adjoint,Spec.drift,gain_apply]
  simp only [term,gram,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib,← Finset.smul_sum,
    Finset.sum_add_distrib,smul_add]
  module

theorem trivial_term (c : ℂ) (X : Operator 2) : term (c • (1 : Operator 2)) X = 0 := by
  simp only [term,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  module

theorem marked_term (m : ℕ) :
    term ((Real.sqrt m : ℂ) • pauliZ) lowering = (-2*(m : ℂ)) • lowering := by
  have hs : (Real.sqrt m : ℂ)*(Real.sqrt m : ℂ) = (m : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg m)
  simp only [term,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    QubitPauli.pauliZ_conjTranspose,Matrix.smul_mul,Matrix.mul_smul,lowering_left,lowering_right,
    pauliZ_sq,Matrix.one_mul,Matrix.mul_one,smul_smul,hs]
  module

theorem single_term (j : Fin m) (b : Bool) :
    (model j b).generator lowering =
      (if b then -2*(m : ℂ) else 0) • lowering := by
  rw [generator_sum,Finset.sum_eq_single j]
  · have hh : (model j b).ham = 1 := rfl
    rw [hh,Matrix.one_mul,Matrix.mul_one,sub_self,smul_zero,zero_add]
    cases b
    · simp only [model,ite_true,Bool.false_eq_true,ite_false,trivial_term,zero_smul]
    · simp only [model,ite_true,marked_term]
  · intro i _ hi
    have he : (model j b).jump i = 1 := by simp [model,hi]
    rw [he]
    simpa only [one_smul] using trivial_term 1 lowering
  · simp

/-- The query input at duration 1/m has total normalized time two. -/
theorem scaled (j : Fin m) (b : Bool) : (1/(m:ℝ))*(model j b).size = 2 := by
  have hm := j.pos
  rw [size]
  field_simp

/-- The output channels for fixed hidden address and hidden bit. -/
def target (j : Fin m) (b : Bool) := (model j b).flow (1/m) (by positivity)

theorem response (j : Fin m) (b : Bool) :
    target j b lowering = (if b then (Real.exp (-2) : ℂ) else 1) • lowering := by
  have hm := j.pos
  have h := lindbladSemigroup_eigenmode (model j b).model lowering _ (single_term j b) (1/m)
  have he : ((1/(m:ℝ) : ℝ) : ℂ) * (if b then -2*(m : ℂ) else 0) =
      if b then ((-2:ℝ):ℂ) else 0 := by
    push_cast
    cases b <;> simp
    field_simp
  rw [he] at h
  cases b <;> simpa only [target,Spec.flow,ite_true,ite_false,Bool.false_eq_true,
    Complex.exp_zero,Complex.ofReal_exp] using! h

end Qatlib.Papers.LindbladSim16.MainResults.SparseBound
