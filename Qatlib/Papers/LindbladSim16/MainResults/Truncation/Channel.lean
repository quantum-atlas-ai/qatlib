/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Compare

@[expose] public section

/-!
# One physical amplified channel on the compressed registers

The loss estimate is applied before constructing the two projectors.
The compiled channel therefore does not require either uncompressed
reflection to preserve a truncated subspace.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

theorem compressed_pos (hz : R.coeff z.1 z.2 = 1) (n h : ℕ) :
    0 < (compressed R z n h).weight :=
  zero_lt_one.trans_le (compressed_ge R z hz n h)

theorem compressed_le (h : ℕ) (hw : R.weight^n ≤ 4) :
    (compressed R z n h).weight^1 ≤ 4 := by
  rw [pow_one]
  exact (compressed_weight R z n h).trans hw

/-- Actual channel on the two low-weight registers and a dilution qubit. -/
def channel (hz : R.coeff z.1 z.2 = 1) (h : ℕ) (hw : R.weight^n ≤ 4) :
    QuantumChannel D D :=
  simulated (compressed R z n h) (vacant z.1 n h) (vacant z n h)
    (compressed_pos R z hz n h) (compressed_le R z h hw)

/-- Comparison with the entire uncompressed product map. -/
theorem channel_error (hz : R.coeff z.1 z.2 = 1) (hw : R.weight^n ≤ 4)
    {b η : ℝ} (hη : 0 ≤ η) (ht : tail z (law R) n h ≤ η^2)
    (hb : ‖errorGram R.op n‖ ≤ b) :
    finiteDiamondNorm ((channel R z hz h hw).map -
      (MatrixMap.of_kraus R.op R.op : Module.End ℂ (Operator D))^n) ≤
      ENNReal.ofReal ((2+(b+4*η))*(b+4*η)+4*η) := by
  have hb' := (norm_nonneg _).trans hb
  have he := simulated_error (compressed R z n h) (vacant z.1 n h) (vacant z n h)
    (compressed_pos R z hz n h) (compressed_le R z h hw)
    (compressed_defect R z hη ht hw hb)
  rw [pow_one] at he
  exact diamond_triangle _ _ _ (by positivity) (by positivity) he
    (compressed_difference R z hη ht hw)

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
