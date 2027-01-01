/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.LocalWord
public import Qatlib.Papers.RiemannQITE25.MainResults.WordError
public import Qatlib.Papers.GroundDBrak24.MainResults.UniformField

@[expose] public section

/-!
# Compiling the Heisenberg DB-QITE word with uniform field

We use the separate XX, YY and ZZ factors described in Section 3.1
of arXiv:2504.01065v1. The two commuting edge layers are specified
by an actual matching certificate. Line and even-cycle placements
are both available, so Equation (16) does not require an implicit
choice of boundary conditions.

Each signed Hamiltonian instruction uses a symmetric product with
`M` repetitions followed by the exact uniform field. The bound is
for this stated sequence, before optional gate cancellation. It
measures error against the unfolded unitary with exact evolutions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.HeisenbergWord

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.GroundDBrak24.MainResults
open BondEdges ChainProgram ParityLayers RegisterTrotter UniformField BondCZ FoldedQueries
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.LocalWord
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open Qatlib.Papers.RiemannQITE25.MainResults.WordError

variable {n m : ℕ} (hn : 2 ≤ n) (E : Fin m → Edge n) (hE : TwoLayers E)
  (J B : ℝ) (M : ℕ)

/-- The signed simulation of `exp(i t H)` with the library's opposite
Hamiltonian-evolution sign convention. -/
def simulation (t : ℝ) : List (ReflectionGate n) :=
  withField .separate E 1 J B (-t) M

/-- Each two-site component uses two entanglers. The first layer appears
twice and the second once per symmetric step. -/
def simulationCost (m M : ℕ) : ℕ := M * ((2 * ((m + 1) / 2) + m / 2) * 6)

/-- The local cubic product-formula error at a signed query time. -/
def allowance (t : ℝ) : ℝ :=
  (|J * (-t)| ^ 3 / (M : ℝ) ^ 2) *
    strangConstant (hamiltonian (oddLayer E) 1) (hamiltonian (evenLayer E) 1)

include hE in
/-- The simulation is legal and its gate count is read from the local list. -/
theorem simulation_spec (t : ℝ) :
    reflectionLegal (simulation E J B M t) ∧
    cnots (simulation E J B M t) = simulationCost m M := by
  have h := field_step_execution .separate E hE 1 J B (-t) M
  rw [← pair_count]
  exact ⟨h.1, h.2.1⟩

variable {a : List (ReflectionGate n)} (ha : reflectionLegal a)

/-- Exact data-only unitary of the selected simulation program. -/
def implemented (w : List (Gate ℝ)) : Matrix.unitaryGroup (Reg n) ℂ :=
  logical ha (fun t => (simulation_spec E hE J B M t).1) w

/-- The chronological, coherent DB-QITE circuit with restored work wires. -/
def circuit (a : List (ReflectionGate n)) (w : List (Gate ℝ)) :
    List (ReflectionGate (n + (n - 1))) :=
  render hn a (simulation E J B M) w

/-- The CNOT circuit implements exactly the data operator used in the
error estimate, including on arbitrary input superpositions. -/
theorem circuit_spec (w : List (Gate ℝ)) :
    let gs := circuit hn E J B M a w
    reflectionLegal gs ∧ cnots gs = charge (cnots a) (simulationCost m M) (6 * n - 6) w ∧
    ∀ ψ, Run 1 (reflectionCompile gs) (reflectionEmbed n ψ) =
      reflectionEmbed n (ApplyGate (implemented E hE J B M ha w).val ψ) := by
  have hs := render_spec hn ha (fun t => (simulation_spec E hE J B M t).1) w
  exact ⟨hs.1, render_cost hn ha (fun t => (simulation_spec E hE J B M t).1)
    (fun t => (simulation_spec E hE J B M t).2) w, hs.2⟩

/-- The translated controlled-Z word has the same action and the
same number of two-wire operations on the same extended register. -/
theorem cz_circuit (w : List (Gate ℝ)) :
    let gs := translate (circuit hn E J B M a w)
    (∀ g ∈ gs, Legal g) ∧ czCount gs = charge (cnots a) (simulationCost m M) (6 * n - 6) w ∧
    ∀ ψ, ApplyGate (program gs) (reflectionEmbed n ψ) =
      reflectionEmbed n (ApplyGate (implemented E hE J B M ha w).val ψ) := by
  obtain ⟨hl,hc,he⟩ := circuit_spec hn E hE J B M ha w
  obtain ⟨hl',he',hc',_⟩ := translate_spec hl
  refine ⟨hl', hc'.trans ((pair_count _).trans hc), fun ψ => ?_⟩
  rw [he', ← run_reflectionCompile]
  exact he ψ

/-- Arbitrary schedules, including both product formulas, pay only for
the simulation occurrences in the actual word. -/
theorem implementation_error (hM : 0 < M) (w : List (Gate ℝ)) :
    ‖(execute (model_hermitian E 1 J B) (zeroAddress n) (LocalWord.unit ha) w).val -
        (implemented E hE J B M ha w).val‖ ≤ simulationBudget (allowance E J M) w := by
  apply simulation_error
  intro t
  rw [norm_sub_rev]
  exact field_step_error .separate E hE 1 J B (-t) M hM

/-- At constant step, the simulation allowance for a single pulse is
multiplied by `3^k-1` over the whole physical preparation. -/
theorem repeated_error (hM : 0 < M) (s : ℝ) (k : ℕ) :
    let w := prepareWord gcStep (fun _ => s) k
    ‖(execute (model_hermitian E 1 J B) (zeroAddress n) (LocalWord.unit ha) w).val -
        (implemented E hE J B M ha w).val‖ ≤
      ((3 : ℝ) ^ k - 1) * allowance E J M (Real.sqrt s) := by
  intro w
  exact (implementation_error E hE J B M ha hM w).trans_eq
    (budget_constant _ (fun t => by simp [allowance, abs_mul]) s k)

end Qatlib.Papers.RiemannQITE25.MainResults.HeisenbergWord
