/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalBound.Corollary

@[expose] public section

/-!
# The local one-term lists still require gates at short times

An idle data wire preserves a particular observable. The target
channel damps that observable at every positive time.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ShortScale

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
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError


open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.LocalBound

variable {n g : ℕ} {t ε : ℝ} {A : Type} [Fintype A] [DecidableEq A]

/-- The normalized local example at an arbitrary nonnegative time. -/
def target (n : ℕ) (ht : 0 ≤ t) := (input (site (n:=n))).spec.flow t ht

theorem short_read (i : Fin n) (ht : 0 ≤ t) :
    (flip i * target n ht (probe {i})).trace = (Real.exp (-(2*t/(n:ℝ))) : ℂ) := by
  have h := lindbladSemigroup_eigenmode _ _ _ (probe_mode site i.pos {i}) t
  rw [local_bias,←Complex.ofReal_mul,show t*(1-2/(n:ℝ)-1) = -(2*t/(n:ℝ)) by ring,
    ←Complex.ofReal_exp] at h
  have h' : target n ht (probe {i}) = (Real.exp (-(2*t/(n:ℝ))) : ℂ) • probe {i} := h
  rw [h',←flip_probe,Matrix.mul_smul,←Matrix.mul_assoc,flip_sq,Matrix.one_mul,
    Matrix.trace_smul,vacuum_trace,smul_eq_mul,mul_one]

theorem required (ht : 0 ≤ t) (he : 0 ≤ ε)
    (hs : ε < 1-Real.exp (-(2*t/(n:ℝ)))) (u : Program (Fin n) A g)
    (hu : finiteDiamondNorm ((realize u).map - target n ht) ≤ ENNReal.ofReal ε) :
    n ≤ 2*g := by
  by_contra! hg
  obtain ⟨i,hi⟩ := idle_exists u (by simpa using hg)
  let Y := ((realize u).map - target n ht) (probe {i})
  have hb : Y.traceNorm ≤ ε :=
    (Reset.test he hu _).trans (mul_le_of_le_one_right he (test_norm i))
  have h := (Matrix.abs_trace_le_traceNorm (flip i * Y)).trans
    ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      ((mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) (l2_norm_unitary_le_one
        (flip_unitary i))).trans hb))
  unfold Y at h
  rw [LinearMap.sub_apply,Matrix.mul_sub,Matrix.trace_sub,idle_read _ hi,short_read] at h
  exact (not_lt_of_ge ((Complex.re_le_norm _).trans h)) hs

end Qatlib.Papers.LindbladSim16.MainResults.ShortScale
