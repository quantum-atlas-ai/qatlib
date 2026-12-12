/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Real.Basic

/-! # Recursive compilation of the double-bracket QSP circuit

Algorithm 1 and Eq. (20) of arXiv:2504.01077 use two primitive families on the
original register: Hamiltonian evolution and phase rotation of the *initial*
state. The word below expands every later state-dependent phase through the
already constructed preparation and its inverse. Lists use matrix-product order.
-/

@[expose] public section

namespace Qatlib.Papers.DoubleBracket25.CompiledWord

/-- The only parameterized gates required by the compilation. -/
inductive Pulse where
  | initialPhase (angle : ℝ)
  | evolution (time : ℝ)

/-- A pulse together with an inverse flag. -/
abbrev Word := List (Pulse × Bool)

/-- Evaluate the word in a group of reversible operators on a fixed register. -/
def evaluate {G : Type*} [Group G] (gate : Pulse → G) : Word → G
  | [] => 1
  | (p, back) :: w => (if back then (gate p)⁻¹ else gate p) * evaluate gate w

/-- Reverse the instructions and invert each pulse. -/
def adjoint (w : Word) : Word := (w.map fun (p, b) => (p, !b)).reverse

/-- Concatenation corresponds to composition in product order. -/
theorem evaluate_append {G : Type*} [Group G] (gate : Pulse → G) (u v : Word) :
    evaluate gate (u ++ v) = evaluate gate u * evaluate gate v := by
  induction u with
  | nil => simp [evaluate]
  | cons a u ih =>
    rcases a with ⟨p, b⟩
    simp [evaluate, ih, mul_assoc]

/-- An expanded adjoint implements the inverse on the same register. -/
theorem evaluate_adjoint {G : Type*} [Group G] (gate : Pulse → G) (u : Word) :
    evaluate gate (adjoint u) = (evaluate gate u)⁻¹ := by
  induction u with
  | nil => simp [adjoint, evaluate]
  | cons a u ih =>
    rcases a with ⟨p, b⟩
    cases b <;> simp [adjoint, evaluate_append, evaluate, ← ih]

/-- Compile a phase about the prepared state using its preparation word. -/
def movingPhase (u : Word) (t : ℝ) : Word := u ++ [(.initialPhase t, false)] ++ adjoint u

/-- The finite commutator in step 7 of Algorithm 1. -/
def commutatorWord (u : Word) (t : ℝ) : Word :=
  let f := movingPhase u t
  let h : Word := [(.evolution t, false)]
  f ++ h ++ adjoint f ++ adjoint h

/-- Emit n consecutive copies of a word. -/
def copies (w : Word) : Nat → Word
  | 0 => []
  | n + 1 => copies w n ++ w

/-- Repeating instructions implements the corresponding operator power. -/
theorem evaluate_copies {G : Type*} [Group G] (gate : Pulse → G) (w : Word) (n : Nat) :
    evaluate gate (copies w n) = evaluate gate w ^ n := by
  induction n with
  | zero => simp [copies, evaluate]
  | succ n ih => simp [copies, evaluate_append, ih, pow_succ]

/-- Extend a preparation by step 8, with the angle and commutator time chosen at step 6–7. -/
def extend (u : Word) (theta t : ℝ) (n : Nat) : Word :=
  movingPhase u theta ++ copies (commutatorWord u t) n ++ u

/-- Interpretation of the emitted word recovers the moving phase times the nth
commutator power, acting on the preceding preparation. -/
theorem compiled_step {G : Type*} [Group G] (gate : Pulse → G) (u : Word)
    (theta t : ℝ) (n : Nat) :
    let U := evaluate gate u
    let P := fun a => U * gate (.initialPhase a) * U⁻¹
    let H := gate (.evolution t)
    evaluate gate (extend u theta t n) =
      P theta * (P t * H * (P t)⁻¹ * H⁻¹) ^ n * U := by
  simp [extend, commutatorWord, movingPhase, evaluate_copies, evaluate_append,
    evaluate_adjoint, evaluate, mul_assoc]

/-- Compile consecutive layers from the empty preparation in Algorithm 1. Each pair
supplies the phase angle and scaled commutator time of one iteration. -/
def compile (n : Nat) (schedule : List (ℝ × ℝ)) : Word :=
  schedule.foldl (fun u step => extend u step.1 step.2 n) []

/-- Adding the final layer reconstructs its moving reflection from exactly the
preparation produced by the preceding schedule. -/
theorem compile_append_layer (n : Nat) (schedule : List (ℝ × ℝ)) (theta t : ℝ) :
    compile n (schedule ++ [(theta, t)]) = extend (compile n schedule) theta t n := by
  simp [compile, List.foldl_append]

end Qatlib.Papers.DoubleBracket25.CompiledWord
