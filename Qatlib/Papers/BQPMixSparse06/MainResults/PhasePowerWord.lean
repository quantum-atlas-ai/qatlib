/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-! The repeated controlled-gate stage before the inverse Fourier transform
in Section 2 of [JanzingWocjan2006]. -/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.BQPMixSparse06.MainResults

open Qatlib.Foundations.QueryWordCore.Circuit

/-- For each control wire j in order, append the 2^j controlled copies. -/
def phasePowerWord {I : Type*} (controlled : ℕ → Matrix I I ℂ) :
    ℕ → Circuit I
  | 0 => []
  | p + 1 => phasePowerWord controlled p ++
      RepeatCircuit [Step.gate (controlled p)] (2 ^ p)

/-- Exactly 2^p−1 controlled copies occur before the inverse Fourier transform. -/
theorem phase_power_count {I : Type*} [Fintype I] [DecidableEq I]
    (controlled : ℕ → Matrix I I ℂ) (p : ℕ) :
    GateCount (phasePowerWord controlled p) = 2 ^ p - 1 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [phasePowerWord, gateCount_append, ih, gateCount_repeatCircuit,
      gateCount_gate, gateCount_nil, Nat.zero_add, Nat.mul_one, pow_succ]
    have hpos : 0 < 2 ^ p := pow_pos (by decide) _
    omega

end Qatlib.Papers.BQPMixSparse06.MainResults
