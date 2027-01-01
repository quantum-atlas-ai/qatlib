/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Instance

@[expose] public section

/-!
# Ordinary gate count for any exact Boolean readout
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Meters

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Visible Shows Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (flip)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob)

variable {I J A : Type} {D n m q r h b a c k u v g : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Conditional
  (Jump Marked Record Selects purifier good proposal path)
open Qatlib.Papers.LindbladSim16.MainResults.Draw (pass)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection
  (initialJump initialMarked chronological term)
open Qatlib.Papers.LindbladSim16.MainResults.Proposal
  (trialBits recordBits recordCode small innerCost jumpCost)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup)
set_option synthInstance.maxSize 4096
open Qatlib.Papers.LindbladSim16.MainResults.Euler

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass identity_branch)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection
  (uniform uniform_prob uniform_unitary jumps indicators)
variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : Native.ProductLists d L)
  {t ε : ℝ}

include hp in
/-- All coherent auxiliary loads, controlled operations and inverses
are included once the record tests and chronological order have been
computed using k Boolean operations. -/
theorem power (ht : 0 ≤ t) (hs : ((2^b:ℕ):ℝ)*(t*L.scale) ≤ Real.log 2)
    (hc : Computes m q b h k) (s : ℕ) :
    Native.Realized d (s*(bits m q b h k+1)) (Rejection.segment L t b h ^ s)
      (cost n m q b h k s) := by
  obtain ⟨y,hy,hn⟩ := hc
  obtain ⟨f,hf,hr⟩ := layout hn
  unfold tests at hf
  let o : Fin (2^b) := ⟨0,by positivity⟩
  have hg := selector L t y f d hp
  have h₀ := tagged hf
  have hu := uniform_unitary b
  have ho : ∀ i, prob (uniform b) o i = 1/((2^b:ℕ):ℝ) := uniform_prob
  have htgt := Rejection.target L ht hs hu ho (selects L t y hy)
  have hP := outer hf (hr _ _ (Proposal.both L ht hs h).1)
  have hB := inner hf (hr _ _ (Proposal.both L ht hs h).2)
  have hc := Refinement.Models.power htgt (word_unitary L t y)
    (Rejection.indicators_unitary L ht hs hu o) (Rejection.jumps_unitary L ht hs hu o h)
    d h₀ hB hP hg
    (Truncation.compressed_pos _ _ (identity_branch L t) (2^b) h)
    (Truncation.compressed_le _ _ h (L.short_weight ht (2^b) hs)) s
  rw [Rejection.physical L ht hs h]
  exact hc

end Qatlib.Papers.LindbladSim16.MainResults.Meters
