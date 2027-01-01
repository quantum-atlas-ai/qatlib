/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalBound.Test
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Witness

@[expose] public section

/-!
# Obstruction to the local logarithmic gate estimate

For n single-wire jumps the uniform norm is one, but at least n/2
ordinary gates are needed at precision 1/(128n). On n=2ᵏ wires this
outgrows every constant multiple of Eq. (11).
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

open Filter

/-- Every circuit meeting the tolerance must touch every data wire. -/
theorem local_lower (hn : 0 < n) (u : Program (Fin n) A g)
    (h : finiteDiamondNorm ((realize u).map - localTarget n) ≤
      ENNReal.ofReal (1/(128*n))) : n ≤ 2*g := by
  by_contra! hg
  obtain ⟨i,hi⟩ := idle_exists u (by simpa using hg)
  exact (not_lt_of_ge (idle_error u hi (by positivity) h)) (local_gap hn)

/-- Eq. (11) with t = 1, m = 2ᵏ, local input norm one. -/
def localPrinted (k : ℕ) := Real.log ((2:ℝ)^k/accuracy k) * Real.log (1/accuracy k) /
    Real.log (Real.log (1/accuracy k))

theorem localPrinted_bound {k : ℕ} (hk : 0 < k) : localPrinted k ≤ 88*(k:ℝ)^2 := by
  have hp : 0 ≤ Real.log (1/accuracy k) := by
    rw [log_accuracy]
    exact mul_nonneg (by positivity) (Real.log_pos one_lt_two).le
  refine le_trans ?_ (GateBound.printed_bound hk)
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (log_lower _))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp

/-- The explicit local family violates every uniform constant in the
printed gate count. The witness uses the equal-size reference norm. -/
theorem equation11_false {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, (input (site (n := 2^k))).spec.size = 1 ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ)
        (u : Program (Fin (2^k)) A g), (g : ℝ) ≤ C * localPrinted k →
        ∃ X : Joint (dim (Fin (2^k))) (dim (Fin (2^k))),
          X.traceNorm = 1 ∧ accuracy k <
            (tensorLeft ((realize u).map - localTarget (2^k)) X).traceNorm := by
  filter_upwards [polynomial (176*C) 2,eventually_ge_atTop 1] with k hk hp
  refine ⟨local_size (by positivity),?_⟩
  intro A _ _ g u hg
  apply normalized_test (accuracy_pos k).le
  intro ha
  rw [accuracy] at ha
  have he : 2^k ≤ 2*g := local_lower (by positivity) u (by simpa only
    [Nat.cast_pow,Nat.cast_ofNat] using ha)
  have hm : (2:ℝ)^k ≤ 2*g := by exact_mod_cast he
  linarith only [hm,hk,hg,mul_le_mul_of_nonneg_left (localPrinted_bound hp) hc]

end Qatlib.Papers.LindbladSim16.MainResults.LocalBound
