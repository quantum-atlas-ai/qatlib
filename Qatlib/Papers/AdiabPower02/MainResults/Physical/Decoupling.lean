/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CornerGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Erasing only the couplings to a chosen unit vector

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}
open Crossing
variable {V : Type} [Fintype V] {A B : Matrix V V ℝ}


namespace Erasure

/-- The part of the action perpendicular to a normalized trial state. -/
def defect (A : Matrix V V ℝ) (v : V → ℝ) : V → ℝ := A *ᵥ v - qform A v • v

/-- The two blocks removed from the Hermitian matrix in the instantaneous basis. -/
def coupling (A : Matrix V V ℝ) (v : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => defect A v i * v j + v i * defect A v j

/-- Basis-independent expression for the matrix B on page 9. -/
def erased (A : Matrix V V ℝ) (v : V → ℝ) := A - coupling A v

/-- The erased part is symmetric, so B remains symmetric. -/
theorem symmetric (h : A.IsHermitian) (v : V → ℝ) : (erased A v).IsHermitian := by
  refine h.sub ?_
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [coupling, Matrix.of_apply, star_trivial]
  ring

/-- The removed residual has zero overlap with its generating state. -/
theorem perpendicular {v : V → ℝ} (A : Matrix V V ℝ) (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ defect A v = 0 := by
  rw [defect,dotProduct_sub,dotProduct_smul,smul_eq_mul,hv,qform,mul_one,sub_self]

/-- The off-block part exchanges the trial direction and its residual. -/
theorem coupling_action (A : Matrix V V ℝ) (v x : V → ℝ) :
    coupling A v *ᵥ x = (v ⬝ᵥ x) • defect A v + (defect A v ⬝ᵥ x) • v := by
  funext i
  simp only [coupling, mulVec_apply_eq_sum, Matrix.of_apply, dotProduct, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

/-- Erasure makes the Rayleigh quotient an exact eigenvalue. -/
theorem isolated (A : Matrix V V ℝ) {v : V → ℝ} (hv : v ⬝ᵥ v = 1) :
    erased A v *ᵥ v = qform A v • v := by
  rw [erased,sub_mulVec,coupling_action,hv,dotProduct_comm,perpendicular A hv,
    zero_smul,add_zero,one_smul,defect,sub_sub_cancel]

/-- A pre-existing eigenvector needs no modification. -/
theorem unchanged {v : V → ℝ} (hv : v ⬝ᵥ v = 1) (he : A *ᵥ v = a • v) :
    erased A v = A ∧ qform A v = a := by
  have hq : qform A v = a := by rw [qform,he,dotProduct_smul,smul_eq_mul,hv,mul_one]
  have hd : defect A v = 0 := by rw [defect,he,hq,sub_self]
  refine ⟨?_,hq⟩
  ext i j
  simp [erased,coupling,hd]

/-- The mean of the two lowest eigenvalues cannot itself be an eigenvalue
unless they coincide, including the case of multiplicity greater than two. -/
theorem coincide [DecidableEq V] [Nontrivial V] (h : A.IsHermitian) {v : V → ℝ} (hv : v ⬝ᵥ v = 1)
    (he : low (symmetric h v) + second (symmetric h v) = 2 * qform A v) :
    low (symmetric h v) = qform A v ∧ second (symmetric h v) = qform A v := by
  have hg := midpoint (symmetric h v) v hv he le_rfl (by simp [isolated A hv])
  have hl : low (symmetric h v) ≤ second (symmetric h v) :=
    low_le (symmetric h v) (nextIndex V)
  constructor <;> linarith

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
