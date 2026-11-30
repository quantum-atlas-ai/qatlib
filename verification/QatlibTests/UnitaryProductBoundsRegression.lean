/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module


import Qatlib.Foundations.OperatorErrors.UnitaryProducts.StateEvolutionBounds
import Qatlib.Foundations.PureStateMath.Qubit
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.NormNum

/-!
# Finite and countable unitary error bounds

Noncommuting qubit gates exercise the public chronological product on a finite Euclidean
space. A unit basis vector on the integer lattice gives a sharp positive trajectory error
under a sign flip, exercising the bound in an infinite-dimensional configuration space.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped lp BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.UnitaryProducts

namespace QatlibTests.UnitaryProductBoundsRegression

private abbrev QubitSpace := EuclideanSpace ℂ Bool

/-- The qubit bit flip as a bounded operator. -/
private def bitFlip : QubitSpace →L[ℂ] QubitSpace :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bool) PauliX

/-- The qubit phase flip as a bounded operator. -/
private def phaseFlip : QubitSpace →L[ℂ] QubitSpace :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bool) PauliZ

/-- The matrix representation sends the bit flip to a unitary. -/
private theorem bit_flip_mem_unitary : bitFlip ∈ unitary (QubitSpace →L[ℂ] QubitSpace) :=
  Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bool)) pauliX_unitary

/-- The matrix representation sends the phase flip to a unitary. -/
private theorem phase_flip_mem_unitary : phaseFlip ∈ unitary (QubitSpace →L[ℂ] QubitSpace) :=
  Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bool)) pauliZ_unitary

/-- The finite-dimensional bit flip and its adjoint have unit operator norm. -/
theorem qubit_flip_norms : ‖bitFlip‖ = 1 ∧ ‖bitFlip.adjoint‖ = 1 :=
  norm_unitary_and_adjoint bit_flip_mem_unitary

/-- A two-gate word with the specified first and second gates. -/
private def twoGates (first second : QubitSpace →L[ℂ] QubitSpace) (i : Fin 2) :
    QubitSpace →L[ℂ] QubitSpace := if i = 0 then first else second

/-- Either order of the two flips gives a word of unitaries. -/
private theorem two_gates_mem_unitary {A B : QubitSpace →L[ℂ] QubitSpace}
    (hA : A ∈ unitary _) (hB : B ∈ unitary _) (i : Fin 2) :
    twoGates A B i ∈ unitary (QubitSpace →L[ℂ] QubitSpace) := by
  by_cases h : i = 0
  · simpa only [twoGates, h, eq_self_iff_true, ite_true] using hA
  · simpa only [twoGates, h, ite_false] using hB

/-- In a two-gate word the second gate acts after the first one. -/
private theorem chronological_two_gates (A B : QubitSpace →L[ℂ] QubitSpace) :
    chronologicalProduct (twoGates A B) = B * A := by
  simp only [chronologicalProduct_succ, chronologicalProduct_zero, mul_one]
  rfl

/-- The ordinary module consumer can unfold the product and observe the two execution orders
give opposite amplitudes on the computational basis input. -/
theorem qubit_word_order :
    let v : QubitSpace := WithLp.toLp 2 (Ket false)
    WithLp.ofLp (chronologicalProduct (twoGates bitFlip phaseFlip) v) true = -1 ∧
    WithLp.ofLp (chronologicalProduct (twoGates phaseFlip bitFlip) v) true = 1 := by
  have hX (b : Bool) : bitFlip (WithLp.toLp 2 (Ket b)) = WithLp.toLp 2 (Ket (!b)) := by
    rw [bitFlip, Matrix.toEuclideanCLM_toLp]
    exact congrArg (WithLp.toLp 2) (applyGate_pauliX_ket b)
  have hZ : phaseFlip (WithLp.toLp 2 (Ket false)) = WithLp.toLp 2 (Ket false) := by
    rw [phaseFlip, Matrix.toEuclideanCLM_toLp, PauliZ]
    congr 1
    funext b
    cases b <;> simp [Matrix.mulVec_diagonal, Ket]
  simp only [chronological_two_gates, mul_apply_eq_comp, hX, hZ]
  constructor
  · rw [phaseFlip, Matrix.toEuclideanCLM_toLp, PauliZ, WithLp.ofLp_toLp, Matrix.mulVec_diagonal]
    simp [Ket]
  · simp [Ket]

/-- The observable change in word order makes the operator error strictly positive, and
the public telescoping estimate bounds it by the two factor errors. -/
theorem qubit_word_error :
    let A := twoGates bitFlip phaseFlip
    let B := twoGates phaseFlip bitFlip
    0 < ‖chronologicalProduct A - chronologicalProduct B‖ ∧
      ‖chronologicalProduct A - chronologicalProduct B‖ ≤ ∑ i, ‖A i - B i‖ := by
  dsimp only
  refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ?_), norm_unitary_chronologicalProduct_sub_le _ _
    (two_gates_mem_unitary bit_flip_mem_unitary phase_flip_mem_unitary)
    (two_gates_mem_unitary phase_flip_mem_unitary bit_flip_mem_unitary)⟩
  intro h
  have heq := congrArg (fun (T : QubitSpace →L[ℂ] QubitSpace) =>
    WithLp.ofLp (T (WithLp.toLp 2 (Ket false))) true) h
  exact (by norm_num : (-1 : ℂ) ≠ 1) (qubit_word_order.1.symm.trans (heq.trans qubit_word_order.2))

private abbrev Lattice := ℓ²(ℤ, ℂ)

/-- The normalized vector supported on lattice site zero. -/
private def atOrigin : Lattice := lp.single 2 0 1

/-- Negating every amplitude is a unitary on the countable configuration space. -/
private theorem neg_identity_mem_unitary : (-(1 : Lattice →L[ℂ] Lattice)) ∈ unitary _ := by
  have h : (-(1 : Lattice →L[ℂ] Lattice)).adjoint = -(1 : Lattice →L[ℂ] Lattice) := by
    simp [ContinuousLinearMap.adjoint_one]
  have hmul : (-(1 : Lattice →L[ℂ] Lattice)) * -(1 : Lattice →L[ℂ] Lattice) = 1 := by
    ext x
    simp [mul_apply_eq_comp]
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, h, hmul]
  exact ⟨rfl, rfl⟩

/-- For a single sign-flip step, keeping the approximate state unchanged incurs exactly
the uniform residual bound of two, with the initial state fixed at the same unit vector. -/
theorem lattice_trajectory_error :
    ‖atOrigin - (-(1 : Lattice →L[ℂ] Lattice)) atOrigin‖ = 2 := by
  have hnorm : ‖atOrigin‖ = 1 := by
    rw [atOrigin, lp.norm_single (p := 2) (by norm_num), norm_one]
  have hgap : atOrigin - (-(1 : Lattice →L[ℂ] Lattice)) atOrigin = (2 : ℂ) • atOrigin := by
    simp [two_smul]
  have hgapNorm : ‖atOrigin - (-(1 : Lattice →L[ℂ] Lattice)) atOrigin‖ = 2 := by
    rw [hgap, norm_smul, hnorm, mul_one]
    exact Complex.norm_two
  apply le_antisymm _ hgapNorm.ge
  simpa using unitary_power_trajectory_error_le neg_identity_mem_unitary
    (fun _ => atOrigin) atOrigin 1 (ε := 2) (fun _ _ => hgapNorm.le)

end QatlibTests.UnitaryProductBoundsRegression
