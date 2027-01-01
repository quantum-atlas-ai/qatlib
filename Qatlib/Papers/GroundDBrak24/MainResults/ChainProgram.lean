/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.RegisterTrotter
public import Qatlib.Papers.GroundDBrak24.MainResults.PauliFactors
import Mathlib.Tactic.Ring

/-!
# Compiling segmented bond schedules

For the products of Eqs. (49)–(51) in [GroundDBrak24], a schedule records
each addressed interaction and its signed duration. The circuit can use a
three-CNOT implementation of the whole interaction or three separate Pauli
rotations. The error refers to the same circuit whose gates are counted.
Counts are for the literal programs before any cancellations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.ChainProgram

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CostModels.Reflection (count pair count_append)
open BondEdges PauliBond PauliFactors SegmentProgram RegisterTrotter

variable {n m k : ℕ}

/-- A chronological list of addressed bonds and signed times. -/
abbrev Plan (n : ℕ) := List (Edge n × ℝ)

/-- Two exact implementations of a two-site factor. -/
inductive Synthesis where
  | fused
  | separate

/-- Pair gates per bond in each implementation. -/
def Synthesis.cost : Synthesis → ℕ
  | .fused => 3
  | .separate => 6

/-- Emit the chosen two-site circuit for one scheduled interaction. -/
def Synthesis.word (s : Synthesis) (Δ : ℝ) (p : Edge n × ℝ) : List (ReflectionGate n) :=
  match s with
  | .fused => p.1.word Δ p.2
  | .separate => (splitPulses p.1 Δ p.2).map emit

/-- Both implementations have the same exact action on the register. -/
theorem Synthesis.word_spec (s : Synthesis) (Δ : ℝ) (p : Edge n × ℝ) :
    Realizes (s.word Δ p) s.cost (HamiltonianEvolution (p.1.term Δ) p.2) := by
  cases s with
  | fused => exact p.1.word_spec Δ p.2
  | separate => exact split_execution p.1 Δ p.2

/-- Compile an entire signed schedule into addressed one-qubit gates and CNOTs. -/
def compile (s : Synthesis) (Δ : ℝ) (p : Plan n) : List (ReflectionGate n) :=
  p.flatMap (s.word Δ)

/-- The separate implementation before erasing the phase labels. -/
def phaseTable (Δ : ℝ) (p : Plan n) : List (Pulse n) :=
  p.flatMap fun b => splitPulses b.1 Δ b.2

/-- Each CNOT is matched in count by one signed phase instruction in the
separate implementation. This holds even when some angles vanish. -/
theorem phase_table_spec (Δ : ℝ) (p : Plan n) :
    (phaseTable Δ p).map emit = compile .separate Δ p ∧
    (angles (phaseTable Δ p)).length = count pair (compile .separate Δ p) := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons b p ih =>
    have ha (u v : List (Pulse n)) : angles (u ++ v) = angles u ++ angles v :=
      List.filterMap_append
    have hc := (split_execution b.1 Δ b.2).2.1
    change _ ∧ (angles (splitPulses b.1 Δ b.2 ++ phaseTable Δ p)).length =
      count pair ((splitPulses b.1 Δ b.2).map emit ++ compile .separate Δ p)
    refine ⟨?_,?_⟩
    · change (splitPulses b.1 Δ b.2 ++ phaseTable Δ p).map emit =
        (splitPulses b.1 Δ b.2).map emit ++ compile .separate Δ p
      rw [List.map_append, ih.1]
    · rw [ha, List.length_append, count_append, hc, ih.2, split_angles]
      rfl

/-- Concatenation of plans concatenates their actual gate lists. -/
theorem compile_append (s : Synthesis) (Δ : ℝ) (p q : Plan n) :
    compile s Δ (p ++ q) = compile s Δ p ++ compile s Δ q := by
  simp [compile]

/-- Repeat a physical plan `M` times. -/
def repeatPlan (M : ℕ) (p : Plan n) : Plan n := (List.replicate M p).flatten

/-- Compiling a repeated schedule emits a copy of every gate per segment. -/
theorem compile_repeat (s : Synthesis) (Δ : ℝ) (M : ℕ) (p : Plan n) :
    compile s Δ (repeatPlan M p) = segments M (compile s Δ p) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    unfold repeatPlan segments at ih ⊢
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
      compile_append, ih]

/-- Reverse the chronological order so that the bond matrices multiply
from left to right in the source's increasing index order. -/
def layer (E : Fin m → Edge n) (t : ℝ) : Plan n :=
  (List.ofFn fun i => (E i,t)).reverse

/-- Matrix and gate count of a single sweep over all the bonds. -/
theorem layer_spec (s : Synthesis) (E : Fin m → Edge n) (Δ t : ℝ) :
    Realizes (compile s Δ (layer E t)) (m * s.cost)
      (List.ofFn fun i => HamiltonianEvolution ((E i).term Δ) t).prod := by
  unfold compile layer
  rw [List.flatMap_def, List.map_reverse, List.map_ofFn]
  exact ordered_spec _ _ (fun i => s.word_spec Δ (E i,t))

/-- Trotter segmentation in Eq. (49). -/
def firstPlan (E : Fin m → Edge n) (t : ℝ) (M : ℕ) : Plan n :=
  repeatPlan M (layer E (t/M))

/-- The repeated ordered product and its exact gate count. -/
theorem first_execution (s : Synthesis) (E : Fin m → Edge n) (Δ t : ℝ) (M : ℕ) :
    Realizes (compile s Δ (firstPlan E t M)) (M * (m * s.cost))
      ((List.ofFn fun i => HamiltonianEvolution ((E i).term Δ) (t/M)).prod ^ M) := by
  rw [firstPlan, compile_repeat]
  exact (layer_spec s E Δ (t/M)).replicate M

/-- First-order error for the emitted gates. On the ring the family has
`n` bonds, including the last-to-first pair from Eq. (48). -/
theorem first_error (s : Synthesis) (E : Fin m → Edge n) (Δ t : ℝ) (M : ℕ) (hM : 0 < M) :
    ‖reflectionProgramMatrix (compile s Δ (firstPlan E t M)) -
      HamiltonianEvolution (hamiltonian E Δ) t‖ ≤
      t^2 / (2*M) * commutatorSum (fun i => (E i).term Δ) := by
  rw [(first_execution s E Δ t M).2.2]
  exact lie_error M _ t hM (fun i => (E i).term_hermitian Δ)

/-- Edges of a matching share no sites. -/
def Matching (E : Fin m → Edge n) : Prop := ∀ i j, i ≠ j → (E i).Apart (E j)

/-- On a matching the ordered gate product is the exact exponential of
the sum. This is the half-step identity used in the correction to Eq. (51). -/
theorem matching_execution (s : Synthesis) (E : Fin m → Edge n) (hE : Matching E) (Δ t : ℝ) :
    Realizes (compile s Δ (layer E t)) (m * s.cost)
      (HamiltonianEvolution (hamiltonian E Δ) t) := by
  have h := layer_spec s E Δ t
  rw [commuting_product (fun i => (E i).term Δ)
    (fun i j hij => (hE i j hij).commute Δ Δ)] at h
  exact h

/-- The symmetric repeated schedule from Eq. (50), with each outer layer
using exactly half the duration of the inner layer. -/
def strangPlan (O : Fin m → Edge n) (E : Fin k → Edge n) (t : ℝ) (M : ℕ) : Plan n :=
  repeatPlan M (layer O (t/(2*M)) ++ layer E (t/M) ++ layer O (t/(2*M)))

/-- The matrix of one symmetric segment for the two matchings. -/
def strangStep (O : Fin m → Edge n) (E : Fin k → Edge n) (Δ t : ℝ) (M : ℕ) : RegOp n :=
  HamiltonianEvolution (hamiltonian O Δ) (t/(2*M)) *
    HamiltonianEvolution (hamiltonian E Δ) (t/M) *
    HamiltonianEvolution (hamiltonian O Δ) (t/(2*M))

/-- Each segment contains two outer sweeps and one inner sweep. This
accounts for every entangling gate, including the two endpoint half steps. -/
theorem strang_execution (s : Synthesis) (O : Fin m → Edge n) (E : Fin k → Edge n)
    (hO : Matching O) (hE : Matching E) (Δ t : ℝ) (M : ℕ) :
    Realizes (compile s Δ (strangPlan O E t M)) (M * ((2*m+k) * s.cost))
      (strangStep O E Δ t M ^ M) := by
  have ho := matching_execution s O hO Δ (t/(2*M))
  have he := matching_execution s E hE Δ (t/M)
  rw [strangPlan, compile_repeat, compile_append, compile_append, strangStep, mul_assoc,
    show (2*m+k) * s.cost = m * s.cost + k * s.cost + m * s.cost by ring]
  exact ((ho.append he).append ho).replicate M

/-- Second-order operator error of the physical program for two matchings.
No commutation is required between the two layers. -/
theorem strang_program_error (s : Synthesis) (O : Fin m → Edge n) (E : Fin k → Edge n)
    (hO : Matching O) (hE : Matching E) (Δ t : ℝ) (M : ℕ) (hM : 0 < M) :
    ‖reflectionProgramMatrix (compile s Δ (strangPlan O E t M)) -
      HamiltonianEvolution (hamiltonian O Δ + hamiltonian E Δ) t‖ ≤
      (|t|^3 / (M : ℝ)^2) * strangConstant (hamiltonian O Δ) (hamiltonian E Δ) := by
  rw [(strang_execution s O E hO hE Δ t M).2.2]
  exact strang_error M _ _ t hM (hamiltonian_hermitian _ _) (hamiltonian_hermitian _ _)

end Qatlib.Papers.GroundDBrak24.MainResults.ChainProgram
