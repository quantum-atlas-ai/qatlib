/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.FreshControls
public import Qatlib.Papers.ImagDBrak24.MainResults.ReferencedBranches

/-!
# Seven-T terminal operation with fresh controls

For this implementation of Eqs. (209)–(210) of [GluzaEtAl2024ImagDBrak],
`n` counts the tested bits. The `n−2` intermediate ANDs use fresh flags.
MCX has an arbitrary target. MCP uses an additional clean phase target,
which is measured and restored before the earlier flags are erased.
Each signed branch includes exactly one variable phase in the MCP case.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.FreshPrograms

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction ReferencedBranches

variable {N : ℕ}
open FreshControls

variable {a b t : Fin N} {cs : Tail N}

/-- The control predicate tests the original data wires, never an auxiliary wire. -/
def active (a b : Fin N) (cs : Tail N) (x : Reg N) : Bool := (inputs a b cs).all x

/-- With a full Toffoli on the final pair, the native T count is `4n−1`
for both target operations. The variable phase is counted separately. -/
theorem exact_cost (hd : Distinct a b t cs) (q : Job) (bits : ℕ → Bool) :
    Costs (chain q bits t a b cs) (4*(inputs a b cs).length-1)
      (3*cs.length+6+feedbackCount q+corrections bits cs.length)
      (cs.length+extra q) (extra q) := by
  have h : 4*(inputs a b cs).length-1 = 4*cs.length+7 := by
    simp only [inputs, List.length_cons, List.length_map]
    omega
  rw [h]
  exact chain_cost hd _ _

/-- Action of the full fresh-flag trace on arbitrary input data and spectator wires. -/
theorem chain_run (hd : Distinct a b t cs) (q : Job) (bits : ℕ → Bool)
    (ψ : QState (Reg N)) (hx : ∀ x, ψ x ≠ 0 → Clean cs x ∧ Ready q (x t)) :
    ApplyGate (effect (chain q bits t a b cs)) ψ =
      scale (cs.length+extra q) • ApplyGate (ideal q t (active a b cs)) ψ :=
  on_state (independent hd) ψ fun x h => chain_basis hd q bits x (hx x h).1 (hx x h).2

/-- The only phase rotation of a controlled phase is on the final flag.
The target and all earlier flags are explicitly measured in reverse order. -/
theorem pulse_trace (a b t : Fin N) (cs : Tail N) (θ : ℝ) (m : Bool) (bits : ℕ → Bool) :
    let w := chain (.mcp θ m) bits t a b cs
    phases w = [(t,θ)] ∧ (records w).map Prod.fst = t :: (cs.map Prod.snd).reverse ∧
    (records w).map Prod.snd = m :: (List.range cs.length).map bits := by
  dsimp only
  induction cs generalizing a b with
  | nil =>
    simp only [chain, terminal, phases_append, records_append, no_phases, no_records,
      erase_records, erase_phases]
    exact ⟨rfl,rfl,rfl⟩
  | cons p cs ih =>
    obtain ⟨c,u⟩ := p
    obtain ⟨hp,hw,hb⟩ := ih u c
    simp only [chain, relative, phases_append, records_append, no_phases, no_records,
      erase_records, erase_phases, List.nil_append, List.append_nil, List.map_append, hp, hw,
      hb, List.length_cons, List.range_succ, List.map_cons, List.map_nil, List.reverse_cons,
      List.cons_append, and_self]

/-- Read the remaining record in chronological order after the first outcome. -/
def tailBits {k : ℕ} (bits : Reg (k+1)) (i : ℕ) : Bool :=
  if h : i < k then bits (Fin.succ ⟨i,h⟩) else false

/-- A controlled-phase program indexed by the entire measured record. -/
def pulse (a b t : Fin N) (cs : Tail N) (θ : ℝ) (bits : Reg (cs.length+1)) : Trace N :=
  chain (.mcp θ (bits 0)) (tailBits bits) t a b cs

/-- Different bit strings index different physical branches, in the order
in which the measurements are actually performed. -/
theorem pulse_record (a b t : Fin N) (cs : Tail N) (θ : ℝ) (bits : Reg (cs.length+1)) :
    (records (pulse a b t cs θ bits)).map Prod.snd = List.ofFn bits := by
  rw [pulse, (pulse_trace _ _ _ _ _ _ _).2.2, List.ofFn_succ]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  have h : i < cs.length := by simpa using hi
  simp [tailBits, h]

variable {R : Type} [Fintype R] [DecidableEq R]

/-- For any entangled input supported on clean flags, the pulse applies
exactly the requested diagonal and returns the auxiliary register to zero. -/
theorem pulse_reference (hd : Distinct a b t cs) (θ : ℝ) (bits : Reg (cs.length+1))
    (ψ : QState (Reg N × R)) (hx : ∀ x r, ψ (x,r) ≠ 0 → Clean cs x ∧ x t = false) :
    ApplyGate (effect (pulse a b t cs θ bits) ⊗ₖ (1 : Matrix R R ℂ)) ψ =
      scale (cs.length+1) • ApplyGate ((Matrix.diagonal fun x =>
        if active a b cs x then Complex.exp ((θ:ℂ)*Complex.I) else 1) ⊗ₖ
          (1 : Matrix R R ℂ)) ψ := by
  rw [← ideal_phase θ (bits 0) t]
  exact on_reference (independent hd) ψ fun x r h =>
    chain_basis hd (.mcp θ (bits 0)) _ x (hx x r h).1 (hx x r h).2

/-- The entire set of records exhausts the input probability. -/
theorem pulse_total (hd : Distinct a b t cs) (θ : ℝ) {ψ : QState (Reg N × R)}
    (hψ : Normalized ψ) (hx : ∀ x r, ψ (x,r) ≠ 0 → Clean cs x ∧ x t = false) :
    (∑ bits, ∑ z, ‖ApplyGate (effect (pulse a b t cs θ bits) ⊗ₖ
        (1 : Matrix R R ℂ)) ψ z‖^2) = 1 :=
  mass_total _ _ (fun bits => .mcp θ (bits 0)) (independent hd) hψ fun bits x r h =>
    chain_basis hd (.mcp θ (bits 0)) _ x (hx x r h).1 (hx x r h).2

end Qatlib.Papers.ImagDBrak24.MainResults.FreshPrograms
