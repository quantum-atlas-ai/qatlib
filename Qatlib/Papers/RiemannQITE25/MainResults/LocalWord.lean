/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.ReflectionCost
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.ReflectionCompile.LocalPreparedAmplification
public import Qatlib.Concepts.Execution.Cost.Reflection.Counts

-- Use the compiler’s internal embedding proof without exposing it in this interface.
import all Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.ReflectionCompile.LocalPreparedAmplification

@[expose] public section

/-!
# A single addressed gate list for a DB-QITE preparation

The mathematical products in arXiv:2504.01065v1 act from right to left.
The compiler below emits gates in chronological order. The initial
preparation and the simulation library act on the data wires alone.
All reference phases share one clean work register which is restored
at each use. The proof identifies the full final state, including
the work wires, for every input superposition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.LocalWord

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
open Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
open Qatlib.Papers.RiemannQITE25.MainResults.ReflectionCost
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open scoped Matrix

variable {n : ℕ}

/-- The two library counters agree on every local gate list. -/
theorem pair_count (gs : List (ReflectionGate n)) :
    Qatlib.Concepts.CostModels.Reflection.count Qatlib.Concepts.CostModels.Reflection.pair gs =
      cnots gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [Qatlib.Concepts.CostModels.Reflection.count,
      Qatlib.Concepts.CostModels.Reflection.pair, cnots, List.filter_cons, Sum.isRight] at * <;> omega

/-- Lift a circuit on the data into the extended register. -/
def onData (gs : List (ReflectionGate n)) : List (ReflectionGate (n + (n - 1))) :=
  gs.map (reflectionLiftGate n)

/-- Legal data circuits preserve the zero workspace and pay exactly their
original CNOT cost. -/
theorem data_spec {gs : List (ReflectionGate n)} (hg : reflectionLegal gs) :
    reflectionLegal (onData gs) ∧ cnots (onData gs) = cnots gs ∧
      ∀ ψ, Run 1 (reflectionCompile (onData gs)) (reflectionEmbed n ψ) =
        reflectionEmbed n (ApplyGate (reflectionProgramMatrix gs) ψ) := by
  refine ⟨?_, ?_, reflectionLiftCompile_embed n gs hg⟩
  · intro g h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact reflectionLiftGate_legal n a (hg a ha)
  · have h (g : ReflectionGate n) : (reflectionLiftGate n g).isRight = g.isRight := by
      rcases g with ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
    simp [onData, cnots, List.filter_map, Function.comp_def, h]

/-- Regard an actual legal program as the unitary it implements. -/
def unit {gs : List (ReflectionGate n)} (h : reflectionLegal gs) :
    Matrix.unitaryGroup (Reg n) ℂ := ⟨reflectionProgramMatrix gs, reflectionProgramMatrix_unitary _ h⟩

variable (hn : 2 ≤ n) (a : List (ReflectionGate n)) (b : ℝ → List (ReflectionGate n))

/-- Compile a single signed query, using the literal adjoint for the warm inverse. -/
def instruction : Gate ℝ → List (ReflectionGate (n + (n - 1)))
  | .warm false => onData a
  | .warm true => onData (reflectionAdjoint a)
  | .diagonal t => phaseProgram n hn t
  | .hamiltonian t => onData (b t)

/-- A chronological list implementing any word in the folded query vocabulary. -/
def render : List (Gate ℝ) → List (ReflectionGate (n + (n - 1)))
  | [] => []
  | g :: w => render w ++ instruction hn a b g

variable {a b} (ha : reflectionLegal a) (hb : ∀ t, reflectionLegal (b t))

/-- Evaluate the same word using the actual preparation and simulation
matrices but the exact data-only reference exponential. -/
def logical (w : List (Gate ℝ)) : Matrix.unitaryGroup (Reg n) ℂ :=
  evaluate (unit ha) (pulse (reference_hermitian (zeroAddress n))) (fun t => unit (hb t)) w

private theorem one_spec (g : Gate ℝ) :
    reflectionLegal (instruction hn a b g) ∧
    ∀ ψ, Run 1 (reflectionCompile (instruction hn a b g)) (reflectionEmbed n ψ) =
      reflectionEmbed n (ApplyGate (Gate.evaluate (unit ha)
        (pulse (reference_hermitian (zeroAddress n))) (fun t => unit (hb t)) g).val ψ) := by
  cases g with
  | warm adj =>
    cases adj
    · exact ⟨(data_spec ha).1, (data_spec ha).2.2⟩
    · have he := data_spec (reflectionAdjoint_legal _ ha)
      rw [reflectionAdjoint_matrix a ha] at he
      exact ⟨he.1, he.2.2⟩
  | diagonal t => exact ⟨(realizes_phase n hn t).1, phase_program_run n hn t⟩
  | hamiltonian t => exact ⟨(data_spec (hb t)).1, (data_spec (hb t)).2.2⟩

/-- Arbitrary preparation words execute on a single register and restore
every scratch bit. The data follow the product of the selected unitaries. -/
theorem render_spec (w : List (Gate ℝ)) :
    reflectionLegal (render hn a b w) ∧
    ∀ ψ, Run 1 (reflectionCompile (render hn a b w)) (reflectionEmbed n ψ) =
      reflectionEmbed n (ApplyGate (logical ha hb w).val ψ) := by
  induction w with
  | nil => simp [render, reflectionLegal, reflectionCompile, logical, evaluate]
  | cons g w ih =>
    rw [render, reflectionLegal_append]
    refine ⟨⟨ih.1, (one_spec hn ha hb g).1⟩, ?_⟩
    intro ψ
    rw [reflectionCompile_append, run_append, ih.2, (one_spec hn ha hb g).2]
    simp only [logical, evaluate, List.map_cons, List.prod_cons]
    rw [← applyGate_mul]; rfl

include ha hb in
/-- Charge CNOTs on the generated chronological list. Hamiltonian
simulations can use any fixed cost independent of their signed time. -/
theorem render_cost {c : ℕ} (hc : ∀ t, cnots (b t) = c) (w : List (Gate ℝ)) :
    cnots (render hn a b w) = charge (cnots a) c (6 * n - 6) w := by
  rw [← sum_charges n hn]
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [render, cnots_append, ih, List.map_cons, List.sum_cons, add_comm]
    congr 1
    cases g with
    | warm adj =>
      cases adj
      · exact (data_spec ha).2.1
      · exact (data_spec (reflectionAdjoint_legal _ ha)).2.1.trans (cnots_adjoint _)
    | diagonal t => rfl
    | hamiltonian t => exact (data_spec (hb t)).2.1.trans (hc t)

end Qatlib.Papers.RiemannQITE25.MainResults.LocalWord
