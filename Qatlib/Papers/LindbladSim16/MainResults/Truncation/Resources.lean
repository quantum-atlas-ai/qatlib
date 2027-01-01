/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Simulation

@[expose] public section

/-!
# The workspace and query unit of the compressed channel

The implementation uses three calls per segment to the compressed
row circuit. The workspace is indexed
by low-weight words and the acceptance flag.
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

open Qatlib.Concepts.RawChannelWord.CptpWordBound

theorem runs_once [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    (R : Rows D J A) (j₀ : J) (z : A) (k : ℕ) (hp : 0 < R.weight) (hw : R.weight^1 ≤ 4) :
    Executes (Tape J A 1) (R.circuit j₀ z)
      (run (List.replicate k (simulated R j₀ z hp hw))) k (3*k) := by
  let U := batch R j₀ z 1
  let a := initial j₀ z 1
  let ok : Tape J A 1 → Bool := success z 1
  refine ⟨full U a ok,a,full_unitary (batch_unitary R j₀ z hp hw) a ok,
    3*1,segment_calls R j₀ z hw,by ring,rfl⟩

set_option synthInstance.maxSize 4096

/-- The exact compressed multiplexed unitary used as a row-call unit.
It includes the loading of the two control registers. -/
def compressedGate (L : Lists D m q) (t : ℝ) (n h : ℕ) :=
  (compressed (L.rows t) (bypass m q) n h).circuit
    (vacant (none : Option (Fin m)) n h) (vacant (bypass m q) n h)

/-- Same physical channel, same workspace and the exact number of
uses of the data-dependent row preparation and selection operations. -/
theorem simulate_cost (L : Lists D m q) {T ε : ℝ} (hT : 0 ≤ T) (he : 0 < ε) :
    let k := segments L.scale T
    let a := allowance k ε
    let n := iterations a
    let h := slots a
    Executes (Space m q n h) (compressedGate L (interval T k n) n h)
      (simulate L hT ε) k (3*k) ∧
    Nonempty (Space m q n h ↪ Fin (2^(bits m q n h))) ∧
    finiteDiamondNorm ((simulate L hT ε).map - L.spec.flow T hT) ≤ ENNReal.ofReal ε := by
  intro k a n h
  let t := interval T k n
  let R := L.rows t
  let z := bypass m q
  have ht := interval_nonneg hT k n
  have hs := short_interval T L.scale (segments_pos L.scale T)
    (iterations_pos a) (segments_le L.scale T)
  have hw : R.weight^n ≤ 4 := L.short_weight ht n hs
  exact ⟨runs_once (compressed R z n h) (vacant z.1 n h) (vacant z n h) k
    (compressed_pos R z (identity_branch L t) n h) (compressed_le R z h hw),
    qubit_capacity _ _ _ _,simulate_bound L hT he⟩

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
