/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.SiteRead
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A local unitary taking any pure state to an orthogonal state

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace OneSite



/-- Choose a unit vector orthogonal to a prescribed pair of real expectations.
The zero pair imposes no condition. -/
theorem plane (x y : ℝ) : ∃ a b : ℝ, a^2+b^2=1 ∧ a*x+b*y=0 := by
  by_cases h : x^2+y^2 = 0
  · exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg y]⟩
  have hp : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  let r := Real.sqrt (x^2+y^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  refine ⟨y/r,-x/r,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,neg_sq,add_comm,show r^2 = _ from Real.sq_sqrt hp.le,
      div_self h]
  · field_simp
    ring

/-- Every real unit combination of X and Z is an allowed one-qubit unitary. -/
theorem rotation {a b : ℝ} (h : a^2+b^2=1) :
    (a:ℂ) • pauliX + (b:ℂ) • pauliZ ∈ unitaryGroup (Fin 2) ℂ := by
  have he : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,pauliX,pauliZ] <;>
    first | ring1 | linear_combination he

/-- The expectation used in the rotation is real even for a complex input. -/
theorem real_expectation (h : A.IsHermitian) (v : EuclideanSpace ℂ (Fin D)) :
    (((⟪v,act A v⟫_ℂ).re:ℝ):ℂ) = ⟪v,act A v⟫_ℂ := by
  have hh : star ⟪v,act A v⟫_ℂ = ⟪v,act A v⟫_ℂ := by
    change (starRingEnd ℂ) ⟪v,act A v⟫_ℂ = _
    rw [inner_conj_symm,← hermitian_pair h]
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im hh
    simp only [Complex.star_def,Complex.conj_im] at hi
    rw [Complex.ofReal_im]
    linarith

/-- A single qubit always supplies an orthogonal comparison vector.
No hypothesis is imposed on its reduced state or on other qubits. -/
theorem orthogonal (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1))
    (v : EuclideanSpace ℂ (Fin D)) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup _ ℂ ∧
      ⟪v,act (place σ j U) v⟫_ℂ = 0 := by
  let X := place σ j pauliX
  let Z := place σ j pauliZ
  have hx : X.IsHermitian := by
    show star (place σ j pauliX) = _
    rw [← map_star, Matrix.star_eq_conjTranspose,pauliX_conjTranspose]
  have hz : Z.IsHermitian := by
    show star (place σ j pauliZ) = _
    rw [← map_star, Matrix.star_eq_conjTranspose,QubitPauli.pauliZ_conjTranspose]
  obtain ⟨a,b,hu,he⟩ := plane ((⟪v,act X v⟫_ℂ).re) ((⟪v,act Z v⟫_ℂ).re)
  refine ⟨_,rotation hu,?_⟩
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    inner_add_right,inner_smul_right,inner_smul_right]
  rw [← real_expectation hx v,← real_expectation hz v]
  exact_mod_cast he

end OneSite

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
