/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalBound.Flip
public import Qatlib.Papers.LindbladSim16.MainResults.LocalBound.Model
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Trace test detecting an untouched wire

The actual channel intertwines the missing bit's flip with left
multiplication, so the test reads exactly one. Local dephasing instead
gives exp(−2/n).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalBound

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

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

theorem vacuum_trace (W : Type) [Fintype W] :
    (probe (∅ : Finset W)).trace = 1 :=
  (Reset.blank_density _).2

theorem vacuum_norm (W : Type) [Fintype W] :
    (probe (∅ : Finset W)).traceNorm = 1 := by
  change (Reset.blank (basis W ∅)).traceNorm = 1
  have h := (Reset.blank_density (basis W ∅)).1.traceNorm_eq_trace
  rw [(Reset.blank_density _).2] at h
  exact congrArg Complex.re h

theorem test_norm (i : W) : (probe {i}).traceNorm ≤ 1 := by
  rw [← flip_probe]
  refine (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans ?_
  rw [vacuum_norm,mul_one]
  exact l2_norm_unitary_le_one (flip_unitary i)

theorem idle_read (u : Program W A g) {i : W} (hi : Idle u i) :
    (flip i * (realize u).map (probe {i})).trace = 1 := by
  rw [← flip_probe,idle_action u hi,← Matrix.mul_assoc,flip_sq,Matrix.one_mul]
  exact ((realize u).tracePreserving _).trans (vacuum_trace W)

theorem ideal_read (i : Fin n) :
    (flip i * localTarget n (probe {i})).trace = (Real.exp (-(2/(n:ℝ))) : ℂ) := by
  rw [local_response,← flip_probe,Matrix.mul_smul,← Matrix.mul_assoc,
    flip_sq,Matrix.one_mul,Matrix.trace_smul,vacuum_trace,smul_eq_mul,mul_one]

theorem idle_error (u : Program (Fin n) A g) {i : Fin n} (hi : Idle u i)
    {ε : ℝ} (he : 0 ≤ ε) (h : finiteDiamondNorm ((realize u).map - localTarget n) ≤
      ENNReal.ofReal ε) : 1 - Real.exp (-(2/(n:ℝ))) ≤ ε := by
  let Y := ((realize u).map - localTarget n) (probe {i})
  have hs : Y.traceNorm ≤ ε :=
    (Reset.test he h _).trans (mul_le_of_le_one_right he (test_norm i))
  have h₁ := (Matrix.abs_trace_le_traceNorm (flip i * Y)).trans
    ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      ((mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) (l2_norm_unitary_le_one
        (flip_unitary i))).trans hs))
  unfold Y at h₁
  rw [LinearMap.sub_apply,Matrix.mul_sub,Matrix.trace_sub,idle_read _ hi,ideal_read] at h₁
  exact (Complex.re_le_norm _).trans h₁

theorem local_gap (hn : 0 < n) :
    1/(128*n) < 1 - Real.exp (-(2/(n:ℝ))) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.add_one_le_exp (2/(n:ℝ))
  rw [Real.exp_neg,← one_div]
  refine lt_of_lt_of_le ?_ (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) he) 1)
  field_simp
  linarith

end Qatlib.Papers.LindbladSim16.MainResults.LocalBound
