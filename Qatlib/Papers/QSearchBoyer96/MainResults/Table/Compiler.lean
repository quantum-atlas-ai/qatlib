/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Fetch

@[expose] public section

/-!
# A complete lookup compiler for marking-query words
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


/-- A query instruction expands to lookup, comparison and lookup. The
compiled word is independent of the contents T of the input table. -/
def compile (f : I → BitVec b → Bool) : Circuit I → Circuit (I × BitVec b)
  | [] => []
  | Step.gate U :: C =>
      Step.gate (TensorGate U (1 : Matrix (BitVec b) (BitVec b) ℂ)) :: compile f C
  | Step.query :: C => Step.query :: Step.gate (testGate f) :: Step.query :: compile f C

variable (f : I → BitVec b → Bool) (C : Circuit I)

omit [Fintype I] in
/-- Two actual value queries and one fixed comparison gate per marking
query. The same clean register is reused for the entire execution. -/
theorem counts :
    QueryCount (compile f C) = 2 * QueryCount C ∧
    GateCount (compile f C) = GateCount C + QueryCount C := by
  induction C with
  | nil => simp [compile,QueryCount,GateCount]
  | cons s C ih =>
    cases s <;> simp only [compile,QueryCount,GateCount] <;> omega

/-- The compiler preserves unitarity of all fixed gates. -/
theorem unitary (hC : IsUnitaryCircuit C) : IsUnitaryCircuit (compile f C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons s C ih =>
    cases s with
    | query =>
      rw [compile,isUnitaryCircuit_query,isUnitaryCircuit_gate,isUnitaryCircuit_query]
      exact ⟨phaseOracle_unitary _,ih ((isUnitaryCircuit_query _).mp hC)⟩
    | gate U =>
      obtain ⟨h,hc⟩ := (isUnitaryCircuit_gate U C).mp hC
      rw [compile,isUnitaryCircuit_gate]
      exact ⟨tensorGate_unitary h (one_mem _),ih hc⟩

/-- State-level correctness, with no assumption on the starting amplitudes.
All data-dependent comparisons in the abstract word are now made by
queries to the same reversible value table. -/
theorem run (T : I → BitVec b) (ψ : QState I) :
    Run (fetch T) (compile f C) (clean b ψ) =
      clean b (Run (PhaseOracle (fun i => f i (T i))) C ψ) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | query => rw [compile,Run,Run,Run,two_reads,ih,Run]
    | gate U => rw [compile,Run,clean_gate,ih,Run]

/-- Marginal output probabilities on the old registers are unchanged. -/
theorem probability (T : I → BitVec b) (ψ : QState I) (A : Finset I) :
    MeasureProb (Run (fetch T) (compile f C) (clean b ψ)) (A ×ˢ Finset.univ) =
      MeasureProb (Run (PhaseOracle (fun i => f i (T i))) C ψ) A := by
  rw [run,clean]
  exact measureProb_tensorState_left (normalized_ket _) _ _

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
