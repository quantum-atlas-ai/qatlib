/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Law

@[expose] public section

/-!
# All indicator words contributing to one Kraus word

A joint word projects to its purifier word. Summing over its remaining
coordinates recovers the ordered product of row operators exactly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

/-- Purifier word associated with a joint control string. -/
def labels (a : Fin n → J × A) : Fin n → J := fun i => (a i).1

/-- Pair the two registers of each control string. -/
def zip (j : Fin n → J) (a : Fin n → A) : Fin n → J × A := fun i => (j i,a i)

/-- Separating the purifier word is a bijection on the full basis. -/
def splitWord (n : ℕ) (J A : Type) :
    ((Fin n → J) × (Fin n → A)) ≃ (Fin n → J × A) :=
  ⟨fun p => zip p.1 p.2,fun a => (labels a,fun i => (a i).2),fun _ => rfl,fun _ => rfl⟩

theorem sum_address [Fintype J] [DecidableEq J] [Fintype A] {M : Type}
    [AddCommMonoid M] (f : (Fin n → J × A) → M) (j : Fin n → J) :
    ∑ a, (if labels a = j then f a else 0) = ∑ a, f (zip j a) := by
  rw [← (splitWord n J A).sum_comp (fun a => if labels a = j then f a else 0),
    Fintype.sum_prod_type,Finset.sum_eq_single j]
  · change (∑ a : Fin n → A, if j = j then f (zip j a) else 0) = _
    simp
  · intro k _ hk
    change (∑ a : Fin n → A, if k = j then f (zip k a) else 0) = 0
    simp [hk]
  · simp

variable (R : Rows D J A)

/-- Product of the scalar coefficients on this path. -/
def scalar (a : Fin n → J × A) := ∏ i, R.coeff (a i).1 (a i).2

/-- Ordered product of the selected system gates. -/
def action (a : Fin n → J × A) : Operator D := word (fun p : J × A => R.gate p.1 p.2) a

theorem action_unitary (a : Fin n → J × A) :
    action R a ∈ Matrix.unitaryGroup _ ℂ := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (ih (fun i => a i.succ)) (R.unitary _ _)

variable [Fintype A]

theorem product_op (j : Fin n → J) :
    ∑ a : Fin n → A, scalar R (zip j a) • action R (zip j a) = word R.op j := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique,word]
    simp [scalar,action,word]
  | succ n ih =>
    rw [sum_word,word]
    let k := fun i : Fin n => j i.succ
    change _ = word R.op k * R.op (j 0)
    rw [← ih k,Rows.op,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [scalar,action,zip,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,word,k,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl

theorem product_mass (j : Fin n → J) :
    ∑ a : Fin n → A, ‖scalar R (zip j a)‖ = ∏ i, R.mass (j i) := by
  simp only [scalar,zip,norm_prod,Rows.mass,coefficientMass]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => A) (fun i a => ‖R.coeff (j i) a‖)).symm

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
