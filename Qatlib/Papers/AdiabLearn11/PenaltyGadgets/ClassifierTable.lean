/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Two-local scores for a binary truth table

[PudenzLidar2013], §V.E, Table I and Eq. (78), assigns a signed agreement score
to an output bit and a Boolean function of two inputs. A product bit shared by
the input pair suffices for every table. The signs below use the computational-basis
Pauli eigenvalue, positive on zero. Comparing all eight basis assignments in each
printed row identifies exactly which rows implement the advertised scores.
-/

@[expose] public section

namespace Qatlib.Papers.AdiabLearn11.PenaltyGadgets

/-- Eigenvalue of Pauli Z on a computational basis bit. -/
def zSign (x : Bool) : ℤ := if x then -1 else 1

/-- A two-local score as a linear combination of the output Pauli term and its
three pair couplings to the inputs and their shared product bit. -/
def localScore (weights : Fin 4 → ℤ) (x y a z : Bool) : ℤ :=
  (weights 0 + weights 1 * zSign x + weights 2 * zSign y + weights 3 * zSign a) * zSign z

/-- Coefficients of the two-local expansion obtained from the four values of a truth table. -/
def localWeights (f : Bool → Bool → Bool) : Fin 4 → ℤ :=
  let bit := fun b : Bool => if b then (1 : ℤ) else 0
  let c := bit (f false false)
  let x := bit (f true false) - c
  let y := bit (f false true) - c
  let a := bit (f true true) - c - x - y
  ![1 - 2*c - x - y - a, x, y, a]

/-- On a valid product ancilla the two-local score is +1 exactly for the correct output
and −1 otherwise, uniformly over every binary Boolean truth table. -/
theorem local_score_correct (f : Bool → Bool → Bool) (x y z : Bool) :
    localScore (localWeights f) x y (x && y) z = if z = f x y then 1 else -1 := by
  cases x <;> cases y <;> cases z <;>
    cases h₀ : f false false <;> cases h₁ : f false true <;>
    cases h₂ : f true false <;> cases h₃ : f true true <;>
    norm_num [localScore, localWeights, zSign, h₀, h₁, h₂, h₃]

/-- Boolean function in row i of Table I, with the low-order bit at input (0,0). -/
def tableFunction (i : Fin 16) (x y : Bool) : Bool :=
  i.val.testBit ((if x then 2 else 0) + (if y then 1 else 0))

/-- The last column of the printed table in the coefficient order (constant, input x,
input y, product ancilla); the whole expression multiplies the output Pauli Z. -/
def printedWeights : Fin 16 → Fin 4 → ℤ :=
  ![![-1,0,0,0], ![0,-1,-1,1], ![-1,0,1,-1], ![0,-1,0,0],
    ![-1,1,0,-1], ![0,0,-1,0], ![-1,1,1,-2], ![0,0,0,-1],
    ![0,0,0,1], ![1,-1,-1,2], ![0,0,1,0], ![1,-1,0,1],
    ![0,1,0,0], ![1,0,-1,1], ![0,1,1,-1], ![1,0,0,0]]

/-- Exactly eight printed rows have an incorrect signed score on at least one
valid assignment. The remaining eight agree on every assignment. -/
theorem printed_score_mismatch_iff :
    ∀ i : Fin 16, (∃ x y z : Bool, localScore (printedWeights i) x y (x && y) z ≠
        (if z = tableFunction i x y then 1 else -1)) ↔
      i ∈ ({0,2,4,6,9,11,13,15} : Finset (Fin 16)) := by
  decide

/-- Pauli Z on a named wire, in the computational basis of the two inputs, their
product ancilla, and the output. -/
def classifierZ (j : Fin 4) : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
  Matrix.diagonal (fun s => (zSign (s j) : ℂ))

/-- The score Hamiltonian as one single-wire and three two-wire Pauli terms. -/
def classifierMatrix (w : Fin 4 → ℤ) : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
  (w 0 : ℂ) • classifierZ 3 +
    (w 1 : ℂ) • (classifierZ 0 * classifierZ 3) +
    (w 2 : ℂ) • (classifierZ 1 * classifierZ 3) +
    (w 3 : ℂ) • (classifierZ 2 * classifierZ 3)

/-- The Pauli Hamiltonian is diagonal on every basis string, including invalid ancillas. -/
theorem classifier_matrix_diagonal (w : Fin 4 → ℤ) :
    classifierMatrix w = Matrix.diagonal (fun s => (localScore w (s 0) (s 1) (s 2) (s 3) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [classifierMatrix, classifierZ, Matrix.diagonal_mul_diagonal, localScore]
    ring
  · simp [classifierMatrix, classifierZ, Matrix.diagonal_mul_diagonal, h]

/-- On a valid shared ancilla, the computational ket is an eigenket of the actual
two-local Hamiltonian with the required signed truth-table eigenvalue. -/
theorem classifier_matrix_on_basis (f : Bool → Bool → Bool) (s : Fin 4 → Bool)
    (hs : s 2 = (s 0 && s 1)) :
    (classifierMatrix (localWeights f)).mulVec (Pi.single s 1) =
      Pi.single s (if s 3 = f (s 0) (s 1) then 1 else -1) := by
  rw [classifier_matrix_diagonal, Matrix.diagonal_mulVec_single, mul_one, hs, local_score_correct]
  split <;> simp

end Qatlib.Papers.AdiabLearn11.PenaltyGadgets
