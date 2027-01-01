/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ConditionalControls

/-!
# Two genuine clean flags in a conditionally clean phase circuit

For `n≥3` tested bits, the native branch cost outside one arbitrary
phase is `8n−13`. Both the phase flag and the first actual AND ancilla
start at zero. Neither readout acts on a borrowed control. The
coherent borrowed subprogram restores those data sites before the
second measurement.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ConditionalPulse

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction

variable {N : ℕ}
open ConditionalControls ReferencedBranches

variable {a b u t : Fin N} {cs : List (Fin N)}

/-- A branch is selected by the terminal flag outcome and the first
clean AND outcome, in this measurement order. -/
def pulse (a b u t : Fin N) (cs : List (Fin N)) (θ : ℝ) (bits : Reg 2) : Trace N :=
  circuit a b u t cs (.mcp θ (bits 0)) (bits 1)

/-- The record contains those two wires only. The physical phase is
applied to the terminal wire with exactly the requested angle. -/
theorem pulse_trace (a b u t : Fin N) (cs : List (Fin N)) (θ : ℝ) (bits : Reg 2) :
    let w := pulse a b u t cs θ bits
    phases w = [(t,θ)] ∧ records w = [(t,bits 0),(u,bits 1)] := by
  dsimp only
  simp only [pulse, circuit, BorrowedCircuit.surround, terminal, relative, phases_append,
    records_append, no_phases, no_records, erase_records, erase_phases]
  exact ⟨rfl,rfl⟩

/-- T count, CZ count, readouts and the variable phase for the same
physical program, including the inverse sweep and the final feedback. -/
theorem pulse_cost (hd : Distinct a b u t cs) (hne : cs ≠ []) (θ : ℝ) (bits : Reg 2) :
    Costs (pulse a b u t cs θ bits) (8*(a :: b :: cs).length-13)
      (6*cs.length+3+(if bits 0 then 1 else 0)+(if bits 1 then 1 else 0)) 2 1 :=
  exact_cost hd hne (.mcp θ (bits 0)) (bits 1)

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The diagonal action is independent of all measurement records and
preserves arbitrary entanglement with the reference register. Both clean
flags are restored on the entire promised subspace. -/
theorem pulse_reference (hd : Distinct a b u t cs) (hne : cs ≠ []) (θ : ℝ) (bits : Reg 2)
    (ψ : QState (Reg N × R)) (hx : ∀ x r, ψ (x,r) ≠ 0 → x u = false ∧ x t = false) :
    ApplyGate (effect (pulse a b u t cs θ bits) ⊗ₖ (1 : Matrix R R ℂ)) ψ =
      scale 2 • ApplyGate ((Matrix.diagonal fun x =>
        if (a :: b :: cs).all x then Complex.exp ((θ:ℂ)*Complex.I) else 1) ⊗ₖ
          (1 : Matrix R R ℂ)) ψ := by
  rw [← ideal_phase θ (bits 0) t]
  exact on_reference (independent hd) ψ fun x r h =>
    circuit_basis hd hne (.mcp θ (bits 0)) (bits 1) x (hx x r h).1 (hx x r h).2

/-- All four records together have unit probability. -/
theorem pulse_total (hd : Distinct a b u t cs) (hne : cs ≠ []) (θ : ℝ)
    {ψ : QState (Reg N × R)} (hψ : Normalized ψ)
    (hx : ∀ x r, ψ (x,r) ≠ 0 → x u = false ∧ x t = false) :
    (∑ bits, ∑ z, ‖ApplyGate (effect (pulse a b u t cs θ bits) ⊗ₖ
        (1 : Matrix R R ℂ)) ψ z‖^2) = 1 :=
  mass_total 2 _ (fun bits => .mcp θ (bits 0)) (independent hd) hψ fun bits x r h =>
    circuit_basis hd hne (.mcp θ (bits 0)) (bits 1) x (hx x r h).1 (hx x r h).2

end Qatlib.Papers.ImagDBrak24.MainResults.ConditionalPulse
