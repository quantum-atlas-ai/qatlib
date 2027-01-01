/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Example.Observe
public import Qatlib.Papers.LindbladSim16.MainResults.Example.Flow

@[expose] public section

/-!
# Cumulative success of the actual circuits

Every all-success branch is a scalar multiple of the damping semigroup
at the accumulated time, even for coherences. The trace computes the
joint probability without an independence assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Example

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {δ t : ℝ}

/-- Repeat a postselected channel whose success factor is independent
of the input. Each application has fresh ancillas. -/
theorem repeated (S : Module.End ℂ (Operator 2)) {p : ℝ}
    (he : ∀ X, S X = (p:ℂ) • lindbladSemigroup Reset.damping t X)
    (n : ℕ) (X : Operator 2) :
    (S^n) X = (p:ℂ)^n • lindbladSemigroup Reset.damping (n*t) X := by
  induction n with
  | zero => simp [lindbladSemigroup_zero_apply]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,he,smul_smul,Nat.cast_succ,add_mul,
      one_mul,add_comm _ t,lindbladSemigroup_add,pow_succ (p:ℂ)]

/-- Both all-success histories simulate exactly the same accumulated
damping, with the two distinct success prefactors. -/
theorem histories (h : 0 ≤ t) (n : ℕ) (X : Operator 2) :
    (Euler.gain (standardObserved (decay t)) ^ n) X =
      (conventional (decay t):ℂ)^n • lindbladSemigroup Reset.damping (n*t) X ∧
    (Euler.gain (channelObserved (decay t)) ^ n) X =
      (direct (decay t):ℂ)^n • lindbladSemigroup Reset.damping (n*t) X := by
  constructor
  · exact repeated _ (fun Y => by rw [standard_post (decay_nonneg h),flow h]) n X
  · exact repeated _ (fun Y => by rw [channel_post (decay_nonneg h),flow h]) n X

/-- The probability of observing success at all n stages. -/
def probability (K : Fin 2 → Operator 2) (n : ℕ) (X : Operator 2) : ℝ :=
  ((Euler.gain K ^ n) X).trace.re

/-- Joint probabilities for arbitrary initial states, including n = 0. -/
theorem probabilities (h : 0 ≤ t) (n : ℕ) {X : Operator 2} (hx : IsDensityOperator X) :
    probability (standardObserved (decay t)) n X = conventional (decay t)^n ∧
    probability (channelObserved (decay t)) n X = direct (decay t)^n := by
  have he := histories h n X
  simp only [probability,he.1,he.2,Matrix.trace_smul,smul_eq_mul,trace_lindbladSemigroup,
    hx.2,mul_one,←Complex.ofReal_pow,Complex.ofReal_re,and_self]

end Qatlib.Papers.LindbladSim16.MainResults.Example
