/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.HigherOrderDefect
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A two-dimensional higher-order double-bracket step

The local bound for [GroundDBrak24], Eq. (25), applies to an off-diagonal
Hamiltonian and a diagonal generator with a nonzero commutator.
-/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.GroundDBrak24

open Qatlib.Papers.GroundDBrak24.MainResults
open Qatlib.Papers.GroundDBrak24.MainResults.HigherOrder
open Matrix

/-- The diagonal qubit generator and off-diagonal Hamiltonian have a nonzero
commutator, and the original five-factor step has a quadratic defect. -/
theorem two_dimensional_defect :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    commutator D H ≠ 0 ∧ ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → opNorm (hoDefect H D 1 s) ≤ c*s^2 := by
  dsimp only
  constructor
  · intro h
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
    norm_num [Qatlib.Papers.GroundDBrak24.MainResults.HigherOrder.commutator,
      Matrix.mul_apply, Fin.sum_univ_two] at h01
  · apply ho_defect_quadratic
    all_goals
      change _ᴴ = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

end QatlibTests.GroundDBrak24
