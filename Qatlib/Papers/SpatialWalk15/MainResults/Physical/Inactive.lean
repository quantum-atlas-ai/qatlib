/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.VisibleSpectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A zero-weight level in the spectral proof of Lemma 1

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Free levels of a three-dimensional test. -/
def testLevels : Fin 3 → ℝ := ![1, 1/2, 0]

/-- A gapped Hermitian input under the assumptions of Lemma 1. -/
def testFree : Matrix (Fin 3) (Fin 3) ℂ := diagonal (fun i => (testLevels i:ℂ))

/-- A unit marked vector with overlap 1/4 and a vanishing middle
coordinate. -/
def testMark : EuclideanSpace ℂ (Fin 3) :=
  plane (ket 0) (ket 2) (1/4) (Real.sqrt 15/4)

/-- The chosen basis is a full eigensystem for the example. -/
theorem test_basis (i : Fin 3) :
    op testFree (EuclideanSpace.basisFun (Fin 3) ℂ i) =
      (testLevels i:ℂ) • EuclideanSpace.basisFun (Fin 3) ℂ i := by
  rw [EuclideanSpace.basisFun_apply]
  change op testFree (ket i) = (testLevels i:ℂ) • ket i
  ext1 j
  rw [apply_column,testFree,Matrix.diagonal_apply,PiLp.smul_apply,ket_at]
  by_cases he : j = i <;> simp [he]

/-- Real diagonal entries make this model Hermitian. -/
theorem test_selfadjoint : testFree.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i = j <;> simp [testFree,h,Ne.symm]

/-- The spectral ratio is one half. -/
theorem test_gap : Gap testFree (ket 0) (1/2) := by
  have hb : ∀ j : Fin 3, j ≠ 0 → |testLevels j| ≤ 1/2 := by
    intro j
    fin_cases j <;> norm_num [testLevels]
  have hu := spectral_gap _ 0 testLevels test_selfadjoint test_basis rfl
    (by norm_num) (by norm_num) hb
  rw [EuclideanSpace.basisFun_apply] at hu
  exact hu

/-- Normalization and marked amplitude on the initial eigenstate. -/
theorem test_input : ‖testMark‖ = 1 ∧ ⟪ket 0,testMark⟫_ℂ = 1/4 := by
  constructor
  · rw [testMark,plane_norm (ket_norm _) (ket_norm _) (by simp [read_ket,ket_at]),
      div_pow (Real.sqrt 15),Real.sq_sqrt (by norm_num)]
    norm_num
  rw [read_ket]
  simp [testMark,plane,ket_at]

/-- The invisible line is an actual eigenstate of the perturbed matrix. -/
theorem test_inactive :
    ⟪testMark,ket 1⟫_ℂ = 0 ∧
    op (testFree+target testMark) (ket 1) = ((1/2:ℝ):ℂ) • ket 1 := by
  have hz : ⟪testMark,ket 1⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    simp [testMark,plane,read_ket,ket_at]
  have he := test_basis 1
  rw [EuclideanSpace.basisFun_apply] at he
  exact ⟨hz,unchanged he hz⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
