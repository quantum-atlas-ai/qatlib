/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.MonitoredShad23.RecordEffects

@[expose] public section

namespace QatlibTests.Papers.MonitoredShad23

open Matrix Qatlib Qatlib.Papers.MonitoredShad23
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open scoped BigOperators

/-- The monitored Kraus record has the weights of the dual state ensemble, those weights sum
to one, and the dual state ensemble averages back to the maximally mixed input. -/
theorem record_ensemble {O : Type*} [Fintype O] {d : ℕ}
    (K : O → Operator d) (complete : ∑ b, (K b)ᴴ * K b = 1) (hd : d ≠ 0) (o : O) :
    instrumentProb (Instrument.ofKraus K complete) ((d : ℝ)⁻¹ • (1 : Operator d)) o =
        recordWeight (K o) ∧
      (∑ b, recordWeight (K b)) = 1 ∧
      (∑ b, weightedState (K b)) = (d : ℝ)⁻¹ • (1 : HermitianMat (Fin d) ℂ) := by
  exact ⟨mixed_record_prob K complete o, record_weights_sum K complete hd,
    weighted_states_sum K complete⟩

end QatlibTests.Papers.MonitoredShad23
