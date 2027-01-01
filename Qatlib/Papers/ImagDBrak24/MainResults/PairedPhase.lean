/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.PhaseTrace

/-!
# Parity of the literal coherent conjugation

Equation (210) of [GluzaEtAl2024ImagDBrak] sandwiches the variable
phase between a unitary word and its adjoint. When both halves are
emitted gate by gate without measurement or cancellation, the T count
outside that phase is even. The result concerns this expansion only
and does not give a lower bound for other syntheses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.PairedPhase

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace

variable {N : ℕ}

/-- Reverse a native instruction, counting both signs of T equally. -/
def reverseGate : Instruction N → Instruction N
  | .h a => .h a
  | .x a => .x a
  | .s a inv => .s a (!inv)
  | .t a inv => .t a (!inv)
  | .cz a b => .cz a b

/-- The physical adjoint is obtained in reverse chronological order. -/
def reverseWord (gs : List (Instruction N)) : List (Instruction N) :=
  gs.reverse.map reverseGate

private theorem lower_reverse_gate (g : Instruction N) :
    (reverseGate g).lower = reflectionAdjoint g.lower := by
  have hx : PauliXᴴ = PauliX := Qatlib.Concepts.GateVocabulary.GateVocab.pauli_adjoint 1
  cases g with
  | s a inv | t a inv =>
    cases inv <;> simp [reverseGate, Instruction.lower, reflectionAdjoint, reflectionGateAdjoint]
  | _ => simp [reverseGate, Instruction.lower, reflectionAdjoint, reflectionGateAdjoint,
      feedback, hadamard_conjTranspose, hx]

/-- The reversed native word is the actual adjoint in the register model. -/
theorem lower_reverse (gs : List (Instruction N)) :
    lower (reverseWord gs) = reflectionAdjoint (lower gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h (xs ys : List (ReflectionGate N)) :
        reflectionAdjoint (xs ++ ys) = reflectionAdjoint ys ++ reflectionAdjoint xs := by
      simp [reflectionAdjoint]
    change lower (reverseWord (g :: gs)) = reflectionAdjoint (g.lower ++ lower gs)
    rw [h, ← ih, ← lower_reverse_gate]
    simp [lower, reverseWord]

/-- The native instruction counts do not change upon taking the adjoint. -/
theorem reverse_cost (gs : List (Instruction N)) :
    tCount (reverseWord gs) = tCount gs ∧ czCount (reverseWord gs) = czCount gs := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    have h : reverseWord (g :: gs) = reverseWord gs ++ [reverseGate g] := by simp [reverseWord]
    unfold tCount czCount at ih ⊢
    rw [h]
    cases g <;> simp [reverseGate,ih.1,ih.2]

/-- Literal chronological expansion of `U P(θ) U†`. -/
def paired (gs : List (Instruction N)) (i : Fin N) (θ : ℝ) : Trace N :=
  emit (reverseWord gs) ++ [.phase i θ] ++ emit gs

/-- Both native halves are paid in full. There is exactly one variable
phase, no measurements, and the matrix is the stated conjugation. -/
theorem paired_spec (gs : List (Instruction N)) (hl : reflectionLegal (lower gs))
    (i : Fin N) (θ : ℝ) :
    Costs (paired gs i θ) (2*tCount gs) (2*czCount gs) 0 1 ∧
    effect (paired gs i θ) =
      reflectionProgramMatrix (lower gs) * wireGate N i (Rz θ) *
        (reflectionProgramMatrix (lower gs))ᴴ := by
  have hr : reflectionLegal (lower (reverseWord gs)) := by
    rw [lower_reverse]
    exact reflectionAdjoint_legal _ hl
  have h := ((native_cost _ hr).append (phase_cost i θ)).append (native_cost _ hl)
  rw [(reverse_cost gs).1, (reverse_cost gs).2, add_zero, add_zero] at h
  rw [two_mul, two_mul]
  refine ⟨h,?_⟩
  rw [paired, effect_append, effect_append, effect_emit, effect_emit, lower_reverse,
    reflectionAdjoint_matrix _ hl, effect, effect, operator, Matrix.one_mul, Matrix.mul_assoc]

/-- Neither odd literal total can count both unoptimized adjoint halves.
The count excludes the single continuously parameterized phase. -/
theorem paired_even (gs : List (Instruction N)) (hl : reflectionLegal (lower gs))
    (i : Fin N) (θ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    let c := tCount (gates (paired gs i θ))
    Even c ∧ c ≠ 8*n-13 ∧ c ≠ 4*n-1 := by
  intro c
  have h : c = 2*tCount gs := (paired_spec gs hl i θ).1.2.1
  exact ⟨⟨tCount gs,by omega⟩,by omega,by omega⟩

end Qatlib.Papers.ImagDBrak24.MainResults.PairedPhase
