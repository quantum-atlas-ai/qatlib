/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Dilution.Repeated

@[expose] public section

/-!
# End-to-end compression with the same physical dilution before and after the cutoff
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Dilution

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

set_option synthInstance.maxSize 4096

/-- Replace r multiplexed operations by h on every forward or inverse
traversal. Neither the Euler grid nor the dilution angle changes. The
physical output is compared directly with the uncompressed channel,
and independently with the desired evolution. -/
theorem physical (L : Lists D m q) {T ε : ℝ} (hT : 0 ≤ T) (he : 0 < ε) :
    let k := segments L.scale T
    let a := allowance k (ε/2)
    let r := iterations a
    let h := slots a
    let R := L.rows (interval T k r)
    let z := bypass m q
    let U := execute L hT (segments_pos L.scale T) (iterations_pos a) (segments_le _ _)
    let V := program L hT (ε/2)
    Executes (Tape (Option (Fin m)) (Label m q) r) (R.circuit z.1 z.2) U k (3*k*r) ∧
    Executes (Space m q r h) (encoded R z r h) V k (3*k) ∧
    3*k*(selections R z r h).length = 3*k*h ∧
    Nonempty (Space m q r h ↪ Fin (2^(bits m q r h))) ∧
    finiteDiamondNorm (V.map-U.map) ≤ ENNReal.ofReal (113*ε/160) ∧
    finiteDiamondNorm (V.map-L.spec.flow T hT) ≤ ENNReal.ofReal (21*ε/32) := by
  intro k a r h R z U V
  have hk := segments_pos L.scale T
  have hs := short_interval T L.scale hk (iterations_pos a) (segments_le L.scale T)
  have hw := L.short_weight (interval_nonneg hT k r) r hs
  have hp : 0 < ε/2 := by positivity
  have hv := compare_program L hT hp
  have h₀ := replacement_error L hT hp
  have h₁ := simulate_bound L hT hp
  refine ⟨execution_cost L hT hk (iterations_pos a) (segments_le _ _),
    fixed_execution R z rfl rfl hw h k,?_,qubit_capacity _ _ _ _,?_,?_⟩
  · rw [selections_length]
  · refine (diamond_triangle _ _ _ (by positivity) (by positivity) hv h₀).trans_eq ?_
    congr 1
    ring
  · refine (diamond_triangle _ _ _ (by positivity) (by positivity) hv h₁).trans_eq ?_
    congr 1
    ring

end Qatlib.Papers.LindbladSim16.MainResults.Dilution
