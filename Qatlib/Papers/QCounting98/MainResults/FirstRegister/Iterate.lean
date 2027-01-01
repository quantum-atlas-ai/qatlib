/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.FirstRegister.Preparation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual two-qubit iterate from the first-register reading of equation (2)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.FirstRegister

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Papers.QCounting98.MainResults.Boundary

/-- Equation (2) with both phase factors equal to minus one. -/
def Q : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  A * (-preparedMark firstZeroSet) * Aᴴ * preparedMark marked

theorem legal : Q ∈ unitaryGroup (Bool × Bool) ℂ := by
  have hf : -preparedMark firstZeroSet ∈ unitaryGroup (Bool × Bool) ℂ := by
    have hz := firstZero_unitary
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hz ⊢
    rw [conjTranspose_neg, neg_mul_neg, hz]
  have hm := (prepared_aa_reflection_and_access A (false, false) marked unitary).1
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ unitary hf)
    (conjTranspose_mem_unitaryGroup unitary)) hm

private theorem action (a b c d : ℂ) :
    ApplyGate A (vec a b c d) =
      vec ((a+c)/2+h*b) (h*(a-c)) ((a+c)/2-h*b) d := by
  funext x
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;>
    simp [A, ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vec] <;> ring

private theorem adjoint_action (a b c d : ℂ) :
    ApplyGate Aᴴ (vec a b c d) =
      vec ((a+c)/2+h*b) (h*(a-c)) ((a+c)/2-h*b) d := by
  funext x
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;>
    simp [A, ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vec,
      map_ofNat, conj_h] <;> ring

private theorem first (a b c d : ℂ) :
    ApplyGate (-preparedMark firstZeroSet) (vec a b c d) = vec a b (-c) (-d) := by
  rw [ApplyGate, Matrix.neg_mulVec, preparedMark, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← ApplyGate, ← Collapse]
  funext x
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> simp [collapse_apply, firstZeroSet, vec] <;> ring

private theorem sign (a b c d : ℂ) :
    ApplyGate (preparedMark marked) (vec a b c d) = vec a b (-c) (-d) := by
  rw [ApplyGate, preparedMark, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← ApplyGate, ← Collapse]
  funext x
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> simp [collapse_apply, marked, vec] <;> ring

/-- The result differs from the usual amplification rotation already on its
first use. This formula acts on every vector of the full two-qubit space. -/
theorem step (a b c d : ℂ) :
    ApplyGate Q (vec a b c d) = vec ((a+c)/2+h*b) (h*(a-c)) (h*b-(a+c)/2) d := by
  rw [Q, applyGate_mul, applyGate_mul, applyGate_mul, sign, adjoint_action, first, action]
  congr 1
  · linear_combination (a+c) * square
  · ring
  · linear_combination -(a+c) * square
  · ring

end Qatlib.Papers.QCounting98.MainResults.FirstRegister
