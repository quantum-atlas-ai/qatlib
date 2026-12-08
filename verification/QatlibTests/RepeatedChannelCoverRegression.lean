module

import Qatlib.Papers.GenCaro21.CircuitRisk.RepeatedChannelCover

set_option autoImplicit false
set_option warningAsError true

open scoped ENNReal
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.GenCaro21.CircuitRisk

example {D : ℕ} (C E : Bool → QuantumChannel D D) (r s : ℝ≥0∞)
    (h₀ : finiteDiamondNorm ((C false).map - (E false).map) ≤ r)
    (h₁ : finiteDiamondNorm ((C true).map - (E true).map) ≤ s) :
    finiteDiamondNorm ((channelWord C [false, true, false]).map -
      (channelWord E [false, true, false]).map) ≤ r + s + r := by
  have h (b : Bool) :
      finiteDiamondNorm ((C b).map - (E b).map) ≤ (if b then s else r) := by
    cases b
    · exact h₀
    · exact h₁
  simpa [add_assoc] using
    channel_word_of_local_bounds C E [false, true, false] (fun b => if b then s else r) h

example {D : ℕ} (init C : Bool → QuantumChannel D D) (movement : Bool → ℝ≥0∞)
    (h : ∀ i, finiteDiamondNorm ((C i).map - (init i).map) ≤ movement i) :
    ∃ S : Finset (QuantumChannel D D), S.card ≤ 1 ∧
      ∃ F ∈ S, finiteDiamondNorm ((channelWord C [false, true, false]).map - F.map) ≤
        movement false + (movement true + movement false) := by
  obtain ⟨S, hS, hc⟩ := exists_channel_word_cover_with_frozen_slots [false, true, false]
    ∅ (fun _ => ∅) init (fun _ => 0) movement
  refine ⟨S, by simpa using hS, ?_⟩
  simpa using hc C (by simp) (by simpa using h)
