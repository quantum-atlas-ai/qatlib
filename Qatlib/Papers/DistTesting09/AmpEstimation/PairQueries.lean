/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# Independent readouts through a shared query port

A physical oracle port is used on two fresh inputs. The result is the tensor of the
two individual answers, so events on the two input–output copies are independent.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.DistTesting09.AmpEstimation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Query the active copy, exchange the two copies, query the new active copy, and restore order. -/
def pairedQueries : Circuit (I × I) :=
  [.query, .gate (permMatrix Prod.swap), .query, .gate (permMatrix Prod.swap)]

private theorem exchange_copies (ψ φ : QState I) :
    ApplyGate (permMatrix Prod.swap) (TensorState ψ φ) = TensorState φ ψ := by
  funext p
  rcases p with ⟨i,j⟩
  rw [applyGate_permMatrix Prod.swap_swap, tensorState_apply]
  change ψ j * φ i = φ i * ψ j
  exact mul_comm _ _

/-- Actual execution through a single well-defined oracle port applies the oracle once on each
copy and preserves the tensor product between them. -/
theorem paired_query_state (O : Matrix I I ℂ) (ψ φ : QState I) :
    Run (TensorGate O (1 : Matrix I I ℂ)) pairedQueries (TensorState ψ φ) =
      TensorState (ApplyGate O ψ) (ApplyGate O φ) := by
  simp only [pairedQueries, run_query, run_gate, run_nil, applyGate_tensorGate,
    applyGate_one, exchange_copies]

/-- Product readout probabilities factor in the checked two-query circuit. -/
theorem paired_query_readout (O : Matrix I I ℂ) (ψ φ : QState I) (A B : Finset I) :
    IsUnitaryCircuit (pairedQueries (I := I)) ∧
    QueryCount (pairedQueries (I := I)) = 2 ∧
      MeasureProb (Run (TensorGate O (1 : Matrix I I ℂ)) pairedQueries (TensorState ψ φ))
        (A ×ˢ B) = MeasureProb (ApplyGate O ψ) A * MeasureProb (ApplyGate O φ) B := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [pairedQueries, isUnitaryCircuit_query, isUnitaryCircuit_gate,
      isUnitaryCircuit_nil, and_true, and_self]
    exact permMatrix_unitary Prod.swap_swap
  · rw [paired_query_state, measureProb_tensorState_prod]

end Qatlib.Papers.DistTesting09.AmpEstimation
