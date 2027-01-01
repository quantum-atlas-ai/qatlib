/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Address

@[expose] public section

/-!
# Composing lookup words with an independent address computation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J]


/-- Route each query to a clean address, retaining the entire old state
as a spectator. At the end the address is ready to be used again. -/
def routed (a : I → J) (j₀ : J) : Circuit (I × BitVec b) → Circuit ((I × BitVec b) × J)
  | [] => []
  | Step.gate U :: C => Step.gate (TensorGate U 1) :: routed a j₀ C
  | Step.query :: C => Step.gate (routing b a j₀) :: Step.query ::
      Step.gate (routing b a j₀) :: routed a j₀ C

variable (a : I → J) (j₀ : J) (C : Circuit (I × BitVec b))

omit [Fintype I] [Fintype J] in
/-- No additional data accesses, two fixed routing matrices per access. -/
theorem routing_counts :
    QueryCount (routed a j₀ C) = QueryCount C ∧
      GateCount (routed a j₀ C) = GateCount C + 2 * QueryCount C := by
  induction C with
  | nil => simp [routed,QueryCount,GateCount]
  | cons s C ih =>
    cases s <;> simp only [routed,QueryCount,GateCount] <;> omega

theorem routed_unitary (hC : IsUnitaryCircuit C) : IsUnitaryCircuit (routed a j₀ C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons s C ih =>
    cases s with
    | gate U =>
      obtain ⟨h,hc⟩ := (isUnitaryCircuit_gate U C).mp hC
      rw [routed,isUnitaryCircuit_gate]
      exact ⟨tensorGate_unitary h (one_mem _),ih hc⟩
    | query =>
      rw [routed,isUnitaryCircuit_gate,isUnitaryCircuit_query,isUnitaryCircuit_gate]
      exact ⟨routing_unitary b a j₀,routing_unitary b a j₀,ih ((isUnitaryCircuit_query _).mp hC)⟩

/-- The compiled word runs with the untouched data table. -/
theorem routed_run (T : J → BitVec b) (ψ : QState (I × BitVec b)) :
    Run (lookup I T) (routed a j₀ C) (TensorState ψ (Ket j₀)) =
      TensorState (Run (fetch (T ∘ a)) C ψ) (Ket j₀) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | query => rw [routed,Run,Run,Run,redirected,ih,Run]
    | gate U => rw [routed,Run,applyGate_tensorGate,applyGate_one,ih,Run]

/-- The original word's Born marginals survive reversible routing. -/
theorem routed_probability (T : J → BitVec b) (ψ : QState (I × BitVec b))
    (A : Finset (I × BitVec b)) :
    MeasureProb (Run (lookup I T) (routed a j₀ C) (TensorState ψ (Ket j₀)))
      (A ×ˢ Finset.univ) =
      MeasureProb (Run (fetch (T ∘ a)) C ψ) A := by
  rw [routed_run,measureProb_tensorState_left (normalized_ket _)]

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
