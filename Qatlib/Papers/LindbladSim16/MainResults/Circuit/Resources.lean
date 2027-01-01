/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Calls

@[expose] public section

/-!
# Resource certificate for the uncompressed circuit

Each repetition discards an explicit ancillary register. A query to
one controlled LCU row circuit includes its preparation of the purifier.
The query estimate keeps that unit separate from elementary gates.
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

open Qatlib.Concepts.RawChannelWord.CptpWordBound

set_option synthInstance.maxSize 2048

/-- A physical realization by repeated initialization, a charged unitary
and discarding the auxiliary. k counts independent segments. -/
def Executes (A : Type) [Fintype A] [DecidableEq A] (W : Gate J D)
    (C : QuantumChannel D D) (k calls : ℕ) : Prop :=
  ∃ (U : Gate A D) (z : A) (hu : U ∈ Matrix.unitaryGroup _ ℂ) (c : ℕ),
    Calls W U c ∧ calls = k*c ∧
    C = run (List.replicate k
      (reduced (U * encodingFiber (I := Fin D) z) (fiber_iso hu z)))

/-- Dimension of the explicit uncompressed workspace for each segment. -/
theorem tape_size (m q n : ℕ) :
    Fintype.card (Tape (Option (Fin m)) (Label m q) n) =
      ((m+1) * (1+q+m*q^2))^n * 2 := by
  simp only [Tape,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool,label_count]

/-- The very same channel in the error estimate has a derivation with
3kn row calls and exactly k fresh workspaces. -/
theorem execution_cost (L : Lists D m q) {T : ℝ} (hT : 0 ≤ T) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hs : T*L.scale ≤ k * Real.log 2) :
    Executes (Tape (Option (Fin m)) (Label m q) n)
      ((L.rows (interval T k n)).circuit none (zeroLabel m q))
      (execute L hT hk hn hs) k (3*k*n) := by
  let R := L.rows (interval T k n)
  let z := zeroLabel m q
  have hp : 0 < R.weight := L.weight_pos (interval_nonneg hT k n)
  have h : R.weight^n ≤ 4 :=
    L.short_weight (interval_nonneg hT k n) n (short_interval _ _ hk hn hs)
  let U := batch R none z n
  let a := initial (none : Option (Fin m)) z n
  let ok : Tape (Option (Fin m)) (Label m q) n → Bool := success z n
  refine ⟨full U a ok,a,full_unitary (batch_unitary R none z hp h) a ok,
    3*n,segment_calls R none z h,by ring,rfl⟩

/-- A single witness records both the channel and its physical cost
for all inputs, with no optimization or existence postulate. -/
theorem implementation_cost (L : Lists D m q) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    let k := segments L.scale T
    let n := repetitions k ε
    Executes (Tape (Option (Fin m)) (Label m q) n)
      ((L.rows (interval T k n)).circuit none (zeroLabel m q))
      (implementation L hT ε) k (rowCalls L.scale T ε) ∧
    finiteDiamondNorm ((implementation L hT ε).map - L.spec.flow T hT) ≤
      ENNReal.ofReal ε := by
  intro k n
  exact ⟨execution_cost L hT (segments_pos _ _) (repetitions_pos k ε)
    (segments_le _ _),implementation_bound L hT hε⟩

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
