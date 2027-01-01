/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.LieCollision
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalSingle

@[expose] public section

/-!
# The ordered physical terms in Eqs. (56)–(67)

The family has one scaled interaction, one bath term and the system
summands each divided by the number of bath labels. The pairwise
commutator sum is evaluated on that same family.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.ReferenceError.RefTraceError

variable {D L : ℕ}

/-- Extend a system term by the bath identity. -/
def system (H : Operator D) : Joint D := H ⊗ₖ (1 : Operator 2)

/-- Extend the free-bath term by the system identity. -/
def environment (D : ℕ) (ω : ℝ) : Joint D :=
  (1 : Operator D) ⊗ₖ Thermal.energy ω

/-- Free system coefficients are inserted with the share `1/m`. -/
def family (m : ℕ) (H : Fin L → Operator D) (V : Operator D) (ω τ : ℝ) :
    Fin (L+2) → Joint D :=
  Fin.cons ((Real.sqrt τ : ℂ)⁻¹ • Thermal.interaction V)
    (Fin.cons (environment D ω) (fun j => (m : ℂ)⁻¹ • system (H j)))

theorem family_sum (m : ℕ) (H : Fin L → Operator D) (V : Operator D) (ω τ : ℝ) :
    ∑ j, family m H V ω τ j =
      Thermal.limiting (Thermal.share m (∑ j, H j)) V ω τ := by
  have hsum : ∑ j, system (H j) = system (∑ j, H j) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.sum_apply, system, Matrix.kronecker_apply, Finset.sum_mul]
  rw [Fin.sum_univ_succ]
  simp only [family, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.smul_sum, hsum]
  simp only [Thermal.limiting,
    Thermal.joint, Thermal.free, Thermal.share, system, environment, Matrix.smul_kronecker,
    Complex.ofReal_inv]
  abel

theorem family_hermitian (m : ℕ) {H : Fin L → Operator D} (h : ∀ j, (H j).IsHermitian)
    (V : Operator D) (ω τ : ℝ) (j : Fin (L+2)) :
    (family m H V ω τ j).IsHermitian := by
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j
  · simp only [Matrix.IsHermitian, family, Fin.cons_zero, Matrix.conjTranspose_smul,
      (Thermal.interaction_hermitian V).eq]
    simp
  · simp only [Matrix.IsHermitian, family, Fin.cons_zero, Fin.cons_succ, environment,
      Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, (Thermal.energy_hermitian ω).eq]
  · simp only [Matrix.IsHermitian, family, Fin.cons_succ, Matrix.conjTranspose_smul, system,
      Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, (h i).eq]
    simp

theorem comm_cons (A : Joint D) (H : Fin L → Joint D) :
    commCost (Fin.cons A H) = (∑ i, ‖pfComm A (H i)‖) + commCost H := by
  unfold commCost
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp

theorem comm_scale (A B : Joint D) (x y : ℂ) :
    ‖pfComm (x • A) (y • B)‖ = ‖x‖ * ‖y‖ * ‖pfComm A B‖ := by
  have he : pfComm (x • A) (y • B) = (x*y) • pfComm A B := by
    simp only [pfComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, mul_comm]
  rw [he, norm_smul, norm_mul]

theorem free_commute (H : Operator D) (ω : ℝ) :
    pfComm (environment D ω) (system H) = 0 := by
  rw [pfComm, environment, system, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, sub_self]

theorem comm_system (A B : Operator D) :
    ‖pfComm (system A) (system B)‖ = ‖pfComm A B‖ := by
  have he : pfComm (system A) (system B) = system (pfComm A B) := by
    unfold system pfComm
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    ext i j
    simp [sub_mul]
  rw [he, system, l2_norm_kronecker, norm_one, mul_one]

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
