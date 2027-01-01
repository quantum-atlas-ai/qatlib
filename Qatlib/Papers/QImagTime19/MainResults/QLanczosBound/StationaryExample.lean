/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.SampledMinimum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Equality at the last QLanczos vector

A one-qubit Hamiltonian with levels 0 and 1 and a ground-state
initial vector meets the exact imaginary-time assumptions of
arXiv:1901.07653v3. The minimum equals the final energy for every
step size and horizon. This tests the strict reading of “lower than”
on p. 5. It also exhibits the spurious solutions of the unfiltered
generalized equation on p. 12.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.StationaryExample

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate
open Trajectory EvenTable Pencil Minimum SampledMinimum

/-- Single-qubit Hamiltonian with a unit gap. -/
def levels : Matrix Bool Bool ℂ := diagonal fun i => if i then 1 else 0

/-- The initial state is the energy-zero basis state. -/
def ground : State Bool := EuclideanSpace.single false 1

/-- This Hamiltonian is Hermitian. -/
theorem hermitian_levels : levels.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  cases i <;> cases j <;> simp [levels]

/-- The initial state is normalized. -/
theorem norm_ground : ‖ground‖ = 1 := by simp [ground]

/-- The normalized state is available as a trial vector. -/
theorem ground_ne : ground ≠ 0 :=
  norm_ne_zero_iff.mp (norm_ground.trans_ne one_ne_zero)

/-- Direct diagonal evaluation of the imaginary-time filter. -/
theorem action (τ : ℝ) (x : State Bool) (i : Bool) :
    act (FilterScale.filterOp levels τ) x i =
      (if i then (Real.exp (-τ) : ℂ) else 1) * x i := by
  rw [FilterScale.filterOp,levels,← diagonal_smul,Matrix.exp_diagonal]
  simp only [act,PiLp.coe_continuousLinearEquiv,PiLp.coe_symm_continuousLinearEquiv,
    mulVec_diagonal,Pi.coe_exp,Pi.smul_apply]
  cases i <;> simp [NormedSpace.exp_zero,Complex.real_smul,← Complex.exp_eq_exp_ℂ,
    Complex.ofReal_exp]

/-- The Hamiltonian kills the initial state. -/
theorem ground_energy : hamCLM levels ground = 0 := by
  ext i
  cases i <;> simp [ham_apply,levels,ground,act,mulVec_diagonal]

/-- The other one-qubit basis state has energy one. -/
theorem excited_energy :
    hamCLM levels (EuclideanSpace.single true 1) = EuclideanSpace.single true 1 := by
  ext i
  cases i <;> simp [ham_apply,levels,act,mulVec_diagonal]

/-- Every exact raw and normalized column is the very same initial state. -/
theorem fixed (τ : ℝ) (l : ℕ) :
    raw levels τ ground l = ground ∧ column levels τ ground l = ground := by
  have hr : raw levels τ ground l = ground := by
    ext i
    rw [raw,action]
    cases i <;> simp [ground]
  exact ⟨hr, by rw [column,hr,normalize,norm_ground,Complex.ofReal_one,inv_one,one_smul]⟩

/-- Even with two distinct even time labels the difference of their
coefficient vectors is a nonzero common null vector for both matrices. -/
theorem spurious (τ : ℝ) :
    let v := columns levels τ ground 1
    ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ synthesize v x = 0 ∧ gram ℂ v *ᵥ x = 0 ∧
      ∀ e : ℂ, energyMatrix levels v *ᵥ x = e • (gram ℂ v *ᵥ x) := by
  intro v
  let x : Fin 2 → ℂ := ![1,-1]
  have hf (i : Fin 2) : v i = ground := (fixed τ _).2
  have hz : synthesize v x = 0 := by simp [synthesize,Fin.sum_univ_two,hf,x]
  have hs := (gram_kernel v x).mpr hz
  exact ⟨x,fun h => one_ne_zero (congrFun h 0),hz,hs,null_equation levels hs⟩

/-- The physical least root equals the final energy. The strict version
fails even with exact time evolution, a unit gap and positive time. -/
theorem equality (τ : ℝ) (m : ℕ) :
    let v := columns levels τ ground m
    IsLeast {e : ℝ | IsRoot levels v (e : ℂ)} 0 ∧
    subspaceGroundEnergy (hamCLM levels) (trialSpace v) = 0 ∧
    (hamCLM levels).rayleighQuotient (raw levels τ ground (2*m)) = 0 := by
  intro v
  have he : energyMatrix levels v = 0 := by
    ext i j
    rw [energyMatrix,of_apply,show v j = ground from (fixed τ _).2,ground_energy,
      inner_zero_right,Matrix.zero_apply]
  have h := least_root hermitian_levels (last_column levels τ ground_ne m).1
    (column_ne levels τ ground_ne _)
  obtain ⟨x,hx,hxe⟩ := h.1
  have h0 : subspaceGroundEnergy (hamCLM levels) (trialSpace v) = 0 := by
    rw [he,zero_mulVec] at hxe
    exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hxe.symm).resolve_right hx)
  refine ⟨h0 ▸ h,h0,?_⟩
  rw [(fixed τ _).1,ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply,ground_energy,inner_zero_left,map_zero,zero_div]

/-- At time two with step one the physical least generalized root is
explicitly not strictly less than the energy of the final column. -/
theorem strict_counterexample :
    let v := columns levels 1 ground 1
    ¬ subspaceGroundEnergy (hamCLM levels) (trialSpace v) <
      (hamCLM levels).rayleighQuotient (raw levels 1 ground 2) := by
  obtain ⟨_,h₁,h₂⟩ := equality 1 1
  exact not_lt_of_ge (h₂.trans h₁.symm).le

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.StationaryExample
