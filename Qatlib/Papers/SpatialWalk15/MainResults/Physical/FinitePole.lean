/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Inactive
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A removable term in equation 17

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

/-- Exact weights in the three-dimensional example. -/
theorem test_weights :
    ‖⟪ket 0,testMark⟫_ℂ‖^2 = 1/16 ∧
    ‖⟪ket 1,testMark⟫_ℂ‖^2 = 0 ∧ ‖⟪ket 2,testMark⟫_ℂ‖^2 = 15/16 := by
  refine ⟨?_,?_,?_⟩
  · rw [test_input.2]
    norm_num
  · rw [← inner_conj_symm,test_inactive.1,map_zero,norm_zero]
    norm_num
  have he : ⟪ket 2,testMark⟫_ℂ = ((Real.sqrt 15/4:ℝ):ℂ) := by
    rw [read_ket]
    simp [testMark,plane,ket_at]
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- After deleting the identically zero term, both sides agree
throughout a neighborhood of the middle energy. -/
theorem test_rational (d : ℝ) :
    secular (EuclideanSpace.basisFun (Fin 3) ℂ) testLevels testMark d =
      (1/16)/(d-1) + (15/16)/d := by
  rw [secular,Fin.sum_univ_three]
  have he (i : Fin 3) : EuclideanSpace.basisFun (Fin 3) ℂ i = ket i :=
    EuclideanSpace.basisFun_apply _ _ _
  simp only [he,test_weights.1,test_weights.2.1,
    test_weights.2.2,zero_div,add_zero]
  simp [testLevels]

/-- The secular sum has a finite two-sided limit of 7/4 at the
unperturbed level 1/2, an actual energy of the perturbed system. -/
theorem missing_pole :
    Tendsto (secular (EuclideanSpace.basisFun (Fin 3) ℂ) testLevels testMark)
      (𝓝 (1/2)) (𝓝 (7/4)) := by
  have hc : ContinuousAt (fun d : ℝ => (1/16)/(d-1) + (15/16)/d) (1/2) := by
    apply ContinuousAt.add
    · exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by norm_num)
    exact continuousAt_const.div continuousAt_id (by norm_num)
  have he := hc.tendsto
  norm_num at he
  exact he.congr (fun d => (test_rational d).symm)

/-- No eigenvector at that energy can be recovered by cancelling
the marked overlap. The invisible eigenstate still exists. -/
theorem inactive_only :
    ¬ ∃ x, op (testFree+target testMark) x = ((1/2:ℝ):ℂ) • x ∧ ⟪testMark,x⟫_ℂ ≠ 0 := by
  rw [visible_iff test_selfadjoint test_basis,test_rational]
  norm_num

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
