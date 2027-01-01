/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Execution
public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Stages
public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Fidelity

@[expose] public section

/-!
# Approximate control encoding through the complete amplified channel
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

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

set_option synthInstance.maxSize 4096

/-- A uniform compression certificate. Each set of h selection
layers lies between E and its inverse. Both intervening
phase tests are therefore in the encoded basis. The comparison keeps
the step count fixed, changes the control registers and adjusts the
dilution angle to the new denominator. -/
theorem physical (L : Lists D m q) {T ε : ℝ} (hT : 0 ≤ T) (he : 0 < ε) :
    let k := segments L.scale T
    let a := allowance k ε
    let n := iterations a
    let h := slots a
    let R := L.rows (interval T k n)
    let z := bypass m q
    E R z n h ∈ Matrix.unitaryGroup _ ℂ ∧
    (∑ b, ‖beforeWord R z.1 z.2 b - unpack z n h (E R z n h) b‖^2) ≤ (2*(a/32))^2 ∧
    Executes (Space m q n h) (encoded R z n h) (simulate L hT ε) k (3*k) ∧
    3*k*(selections R z n h).length = 3*k*h ∧
    Nonempty (Space m q n h ↪ Fin (2^(bits m q n h))) ∧
    finiteDiamondNorm ((simulate L hT ε).map -
      (execute L hT (segments_pos L.scale T) (iterations_pos a) (segments_le _ _)).map) ≤
        ENNReal.ofReal (11*ε/10) ∧
    finiteDiamondNorm ((simulate L hT ε).map - L.spec.flow T hT) ≤ ENNReal.ofReal ε := by
  intro k a n h R z
  have hk := segments_pos L.scale T
  have ha : 0 < a := allowance_pos hk he
  have ht := interval_nonneg hT k n
  have hs := short_interval T L.scale hk (iterations_pos a) (segments_le L.scale T)
  have hc : R.coeff z.1 z.2 = 1 := rfl
  have hg : R.gate z.1 z.2 = 1 := rfl
  refine ⟨E_unitary R z hc n h,?_,?_,?_,qubit_capacity _ _ _ _,
    replacement_error L hT he,simulate_bound L hT he⟩
  · exact prepare_error L ht hs (show 0 < a/32 by positivity)
  · exact encoded_execution R z hc hg (L.short_weight ht n hs) h k
  · rw [selections_length]

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
