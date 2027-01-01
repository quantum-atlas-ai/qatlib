/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Word.Iteration

@[expose] public section

/-!
# Repeated search, the state read out and the access ledger
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Word

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Matrix
open Qatlib.Foundations.MatrixAlgebra.PhaseUnitary

variable {I M L : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L]

/-- The measured word starts with the chosen state preparation. -/
def program (B A : Matrix I I ℂ) (s : I) (β : ℝ) (t : ℕ) : Circuit I :=
  Step.gate B :: RepeatCircuit (iteration A s β) t

/-- Legal unitaries in the order of §II, with exactly one query per
iteration. The fixed gate count includes preparation of the input. -/
theorem resources (B A : Matrix I I ℂ) (s : I) (β : ℝ) (t : ℕ)
    (hB : B ∈ unitaryGroup I ℂ) (hA : A ∈ unitaryGroup I ℂ) :
    IsUnitaryCircuit (program B A s β t) ∧ QueryCount (program B A s β t) = t ∧
      GateCount (program B A s β t) = 3*t+1 := by
  have h : IsUnitaryCircuit (iteration A s β) := by
    simp [iteration, hA, zero_unitary, conjTranspose_mem_unitaryGroup hA]
  refine ⟨(isUnitaryCircuit_gate _ _).mpr ⟨hB, h.repeatCircuit t⟩, ?_, ?_⟩
  · rw [program, QueryCount, queryCount_repeatCircuit]
    simp [iteration,QueryCount]
  · rw [program, GateCount, gateCount_repeatCircuit]
    simp [iteration,GateCount,Nat.mul_comm]

variable (A : Matrix (StateIndex M L) (StateIndex M L) ℂ)
    (hA : A ∈ unitaryGroup _ ℂ) (s : StateIndex M L) (β γ : ℝ)

/-- State after t steps for arbitrary reference and initial amplitudes. -/
def orbit (β γ : ℝ) (η a : QState (StateIndex M L)) (t : ℕ) : QState (StateIndex M L) :=
  (groverStep β γ η)^[t] a

include hA in
/-- Replacing the diffusion macro by its three actual gates preserves all amplitudes. -/
theorem repeated (a : QState (StateIndex M L)) (t : ℕ) :
    Run (generalizedPhaseQuery γ) (RepeatCircuit (iteration A s β) t) a =
      orbit β γ (ApplyGate A (Ket s)) a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [RepeatCircuit, run_append, one A hA, ih, orbit, orbit, Function.iterate_succ_apply]

include hA in
/-- The initial and reference gates are separate. The final Born probability
is the existing generalized readout on those same states. -/
theorem measured (B : Matrix (StateIndex M L) (StateIndex M L) ℂ)
    (j : StateIndex M L) (t : ℕ) :
    let y := Run (generalizedPhaseQuery γ) (program B A s β t) (Ket j)
    y = orbit β γ (ApplyGate A (Ket s)) (ApplyGate B (Ket j)) t ∧
      MeasureProb y (generalizedMarkedEvent M L) =
        generalizedSuccess β γ (ApplyGate A (Ket s)) (ApplyGate B (Ket j)) t := by
  simp only [program,run_gate,repeated A hA,generalizedSuccess,run_generalized_iterations,orbit,
    and_self]

end Qatlib.Papers.RecurGrover00.MainResults.Word
