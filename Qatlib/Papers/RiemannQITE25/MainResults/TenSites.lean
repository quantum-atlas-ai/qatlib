/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.HeisenbergWord
public import Qatlib.Papers.RiemannQITE25.MainResults.ScaledWord

@[expose] public section

/-!
# Ten-site realization with the two-step symmetric product

We take the `i+1` address in Equation (16) of arXiv:2504.01065v1
modulo ten, use `J=1`, and keep `B` arbitrary. Each bond is split
into three commuting Pauli rotations. The symmetric product runs
twice and the uniform field is applied once. This specifies the
boundary condition and schedule behind the counts. The estimates
concern one state preparation, before optimization and repetition
for readout or parameter search. They do not reproduce a particular
Qrisp compilation or empirical accuracy.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TenSites

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.GroundDBrak24.MainResults
open BondEdges ChainProgram ParityLayers RegisterTrotter UniformField BondCZ FoldedQueries
open PauliBond PauliFactors
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
open Qatlib.Papers.RiemannQITE25.MainResults.LocalWord
open Qatlib.Papers.RiemannQITE25.MainResults.HeisenbergWord
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open Qatlib.Papers.RiemannQITE25.MainResults.WordError

/-- The periodic placement of ten bonds. -/
def edges : Fin 10 → Edge 10 := ringEdge (by decide)

/-- Both parity layers consist of disjoint pairs. -/
theorem separated : TwoLayers edges := ring_matchings _ ⟨5,rfl⟩

/-- A single query uses 180 CZ gates and 200 signed phase instructions.
The last twenty phases account for the field on the ten sites. -/
theorem pulse_cost (B t : ℝ) :
    let p := withFieldPulses edges 1 1 B (-t) 2
    czCount (translate (p.map emit)) = 180 ∧ (angles p).length = 200 := by
  have he := field_step_execution .separate edges separated 1 1 B (-t) 2
  have hp := field_phase_table edges 1 1 B (-t) 2
  dsimp only
  rw [hp.1, hp.2, he.2.1, (translate_spec he.1).2.2.1, he.2.1]
  exact ⟨rfl,rfl⟩

/-- State preparation with the same nine clean work wires reused
by all reference pulses. -/
def device (B : ℝ) (a : List (ReflectionGate 10)) (w : List (Gate ℝ)) :
    List (Instruction 19) :=
  translate (circuit (by decide) edges 1 B 2 a w)

variable (B : ℝ) {a : List (ReflectionGate 10)} (ha : reflectionLegal a)

/-- Legality, data semantics, workspace restoration and approximation
error for a single physical controlled-Z word. -/
theorem device_spec (w : List (Gate ℝ)) :
    let V := implemented edges separated 1 B 2 ha w
    let U := execute (model_hermitian edges 1 1 B) (zeroAddress 10) (LocalWord.unit ha) w
    (∀ g ∈ device B a w, Legal g) ∧
    (∀ ψ, ApplyGate (program (device B a w)) (reflectionEmbed 10 ψ) =
      reflectionEmbed 10 (ApplyGate V.val ψ)) ∧
    ‖U.val - V.val‖ ≤ simulationBudget (allowance edges 1 2) w := by
  have hd := cz_circuit (by decide) edges separated 1 B 2 ha w
  exact ⟨hd.1, hd.2.2, implementation_error edges separated 1 B 2 ha (by decide) w⟩

include ha in
/-- Each simulation and reference phase contributes its own two-wire cost. -/
theorem device_cost (w : List (Gate ℝ)) :
    czCount (device B a w) = charge (cnots a) 180 54 w :=
  (cz_circuit (by decide) edges separated 1 B 2 ha w).2.1

include ha in
/-- The group-commutator circuit pays for all three appearances of the
previous preparation. The formula applies in particular to `α=10, β=1`. -/
theorem gc_cost (α β : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    czCount (device B a (ScaledWord.word α β s k)) + 207 = 3 ^ k * (cnots a + 207) := by
  obtain ⟨hu,hh,hp⟩ := ScaledWord.word_counts α β s k
  rw [device_cost B ha, charge, hu, Nat.mul_add]
  omega

include ha in
/-- The higher-order product of Equation (14) has a different exponential
base, despite using the same simulation and reflection routines. -/
theorem higher_cost (φ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    czCount (device B a (prepareWord (higherStep φ) s k)) + 162 =
      5 ^ k * (cnots a + 162) := by
  obtain ⟨hu,hh,hp⟩ := higher_word_counts φ s k
  rw [device_cost B ha, charge, hu, Nat.mul_add]
  omega

/-- Actual simulation error for the reweighting used in Section 4. The
reference duration changes too but has no Trotter error. -/
theorem ten_to_one_error (s : ℝ) (k : ℕ) :
    let w := ScaledWord.word 10 1 (fun _ => s) k
    let V := implemented edges separated 1 B 2 ha w
    let U := execute (model_hermitian edges 1 1 B) (zeroAddress 10) (LocalWord.unit ha) w
    ‖U.val - V.val‖ ≤ ((3 : ℝ) ^ k - 1) *
      allowance edges 1 2 (Real.sqrt (1 / 10) * Real.sqrt s) := by
  intro w V U
  refine (implementation_error edges separated 1 B 2 ha (by decide) w).trans_eq ?_
  unfold w ScaledWord.word
  rw [ScaledWord.budget_adjust]
  exact budget_constant _ (fun t => by simp [allowance, abs_mul]) s k

end Qatlib.Papers.RiemannQITE25.MainResults.TenSites
