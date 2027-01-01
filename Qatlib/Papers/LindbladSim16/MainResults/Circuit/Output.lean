/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Batch
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Error

@[expose] public section

/-!
# Amplified success branch versus the physical output channel

The actual circuit starts at a fixed blank label and discards its entire
ancillary register. It uses the successful list only as an error target.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.BornBridge

variable [Fintype A] [Fintype B]

/-- Changing a Kraus representation cannot change the column Gram matrix. -/
theorem gram_of_map {K : A → Operator D} {L : B → Operator D}
    (h : MatrixMap.of_kraus K K = MatrixMap.of_kraus L L) :
    (columns K)ᴴ * columns K = (columns L)ᴴ * columns L := by
  have ht {J : Type} [Fintype J] (M : J → Operator D) (X : Operator D) :
      (MatrixMap.of_kraus M M X).trace = ((columns M)ᴴ * columns M * X).trace := by
    rw [columns_gram,Finset.sum_mul,Matrix.trace_sum]
    simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
      Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle _ _ _
  ext i j
  have he := congrArg Matrix.trace (LinearMap.congr_fun h (Matrix.single j i 1))
  rw [ht,ht] at he
  simpa [Matrix.trace_mul_single] using he

variable [DecidableEq A] [Fintype J] [DecidableEq J] (R : Rows D J A)

/-- The realized channel uses the full two-reflection unitary. -/
def simulated (j₀ : J) (z : A) {n : ℕ} (hp : 0 < R.weight) (h : R.weight^n ≤ 4) :
    QuantumChannel D D :=
  output (batch R j₀ z n) (batch_unitary R j₀ z hp h) (initial j₀ z n) (success z n)

omit [DecidableEq J] in
/-- Exact Gram defect of the accepted list in terms of the original rows. -/
theorem ideal_defect (z : A) (n : ℕ) :
    (columns (ideal R z n))ᴴ * columns (ideal R z n) - 1 = errorGram R.op n := by
  have he := ideal_map R z n
  rw [kraus_power] at he
  rw [gram_of_map he,columns_gram,errorGram]

/-- The amplified output is close to the nth power of the CP map in
full diamond norm, for any certified nonnegative Gram-defect budget. -/
theorem simulated_error (j₀ : J) (z : A) {n : ℕ}
    (hp : 0 < R.weight) (h : R.weight^n ≤ 4) {b : ℝ} (he : ‖errorGram R.op n‖ ≤ b) :
    finiteDiamondNorm ((simulated R j₀ z hp h).map -
      (MatrixMap.of_kraus R.op R.op : Module.End ℂ (Operator D))^n) ≤
      ENNReal.ofReal ((2+b)*b) := by
  have hu := batch_unitary R j₀ z hp h
  have hs := indicator_scaled (success z n) (batch R j₀ z n)
    (initial j₀ z n) (batch_branch R j₀ z n hp)
  have ha := amplification_error hu (encodingFiber_isIsometry _) (indicator_projector _ _) hs
  rw [ideal_defect] at ha
  rw [← ideal_map R z n]
  exact discard_diamond (W := columns (ideal R z n))
    (fiber_iso (full_unitary hu (initial j₀ z n) (success z n)) _) (ha.trans he)

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
