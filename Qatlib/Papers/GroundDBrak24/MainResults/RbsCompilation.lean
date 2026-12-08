/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-CZ beam splitter used in the warm-start circuit

[GroundDBrak24], Eq. (34) and Appendix IX.1, use a real two-qubit beam splitter.
The circuit consists of Hadamards on both wires at either end, two controlled-Z
gates, and opposite rotations on the two wires between them. We check its actual
matrix in the ordered basis `00, 01, 10, 11`. The rotation parameter in the
matrix is the sine/cosine angle, so the two local angles are half that parameter.
-/

namespace Qatlib.Papers.GroundDBrak24.MainResults.RbsCompilation

/-- One stage in the two-wire beam-splitter decomposition. -/
inductive Stage where
  | hadamardPair
  | controlledZ
  | oppositeRotations
  deriving DecidableEq

/-- The stages of the beam splitter in execution order on the selected wire pair. -/
def stages : List Stage :=
  [.hadamardPair, .controlledZ, .oppositeRotations, .controlledZ, .hadamardPair]

/-- The tensor product of two Hadamards in lexicographically ordered bit pairs. -/
noncomputable def hadamardPair : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     1 / 2, 1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2, 1 / 2]

/-- The controlled-Z matrix gives a negative sign only to the two-excitation state. -/
def controlledZ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, -1]

/-- The tensor product of the real rotations with opposite sine components. -/
def oppositeRotations (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c * c, c * s, -s * c, -s * s;
     -c * s, c * c, s * s, -s * c;
     s * c, s * s, c * c, c * s;
     -s * s, s * c, -c * s, c * c]

/-- Matrix semantics of a simultaneous two-wire stage. -/
noncomputable def stageMatrix (θ : ℝ) : Stage → Matrix (Fin 4) (Fin 4) ℝ
  | .hadamardPair => hadamardPair
  | .controlledZ => controlledZ
  | .oppositeRotations => oppositeRotations (Real.cos (θ / 2)) (Real.sin (θ / 2))

/-- The beam splitter fixes zero and two excitations and rotates the one-excitation plane. -/
noncomputable def beamSplitter (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, Real.cos θ, Real.sin θ, 0;
     0, -Real.sin θ, Real.cos θ, 0;
     0, 0, 0, 1]

/-- The exact symbolic matrix of the four conjugating stages and the two local rotations. -/
theorem stage_product (c s : ℝ) :
    hadamardPair * controlledZ * oppositeRotations c s * controlledZ * hadamardPair =
      !![c ^ 2 + s ^ 2, 0, 0, 0;
         0, c ^ 2 - s ^ 2, 2 * c * s, 0;
         0, -(2 * c * s), c ^ 2 - s ^ 2, 0;
         0, 0, 0, c ^ 2 + s ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, hadamardPair, controlledZ, oppositeRotations] <;>
    ring

/-- The chronological stage list implements Eq. (34) for every real angle. -/
theorem stages_implement_beam_splitter (θ : ℝ) :
    (stages.reverse.map (stageMatrix θ)).prod = beamSplitter θ := by
  have hθ : θ / 2 + θ / 2 = θ := by ring
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := calc
    Real.cos θ = Real.cos (θ / 2 + θ / 2) := congrArg Real.cos hθ.symm
    _ = _ := by rw [Real.cos_add]; ring
  have hsin : Real.sin θ = 2 * Real.cos (θ / 2) * Real.sin (θ / 2) := calc
    Real.sin θ = Real.sin (θ / 2 + θ / 2) := congrArg Real.sin hθ.symm
    _ = _ := by rw [Real.sin_add]; ring
  have hone : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := by
    exact (add_comm _ _).trans (Real.sin_sq_add_cos_sq (θ / 2))
  simp only [stages, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, stageMatrix]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, stage_product]
  simp only [beamSplitter, hone, ← hcos, ← hsin]

/-- The two controlled-Z positions are counted from the execution word. -/
theorem stages_cz_count : (stages.filter (· == .controlledZ)).length = 2 := by
  decide

end Qatlib.Papers.GroundDBrak24.MainResults.RbsCompilation
