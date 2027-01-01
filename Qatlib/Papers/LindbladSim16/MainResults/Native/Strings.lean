/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Local

@[expose] public section

/-!
# Products of arbitrary single-qubit factors in a prescribed data basis

This includes all the Pauli strings of Equations 5 and 6. Scalar phases
can be included in their coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding


/-- A separate local unitary for each data bit. -/
abbrev Factors (n : ℕ) := Fin n → Matrix Bool Bool ℂ

variable (d : Fin D ≃ Reg n)

/-- Full system operator of a tensor product, with no assumed numbering
of the computational basis. -/
def string (V : Factors n) : Operator D :=
  fun x y => ∏ i, V i (d x i) (d y i)

theorem string_one : string d (fun _ => 1) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [string]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (d.injective.ne h)
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem string_mul (V W : Factors n) :
    string d V * string d W = string d (fun i => V i * W i) := by
  ext x y
  rw [Matrix.mul_apply,string]
  simp only [string,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ:=fun _ => Bool) (fun i j => V i (d x i) j * W i j (d y i))]
  rw [← d.sum_comp (fun z => ∏ i, V i (d x i) (z i) * W i (z i) (d y i))]
  simp only [Finset.prod_mul_distrib]

theorem string_adjoint (V : Factors n) :
    (string d V)ᴴ = string d (fun i => (V i)ᴴ) := by
  ext x y
  simp [string,Matrix.conjTranspose_apply]

theorem string_unitary (V : Factors n) (h : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ) :
    string d V ∈ Matrix.unitaryGroup _ ℂ := by
  have he : (string d V)ᴴ * string d V = 1 := by
    rw [string_adjoint,string_mul]
    have hh : ∀ i, (V i)ᴴ * V i = 1 := fun i => (h i).1
    simp only [hh,string_one]
  exact Matrix.mem_unitaryGroup_iff'.mpr he

theorem local_string (i : Fin n) (M : Matrix Bool Bool ℂ) :
    localGate d i M = string d (fun j => if j=i then M else 1) := by
  ext x y
  rw [localGate,Matrix.submatrix_apply,wireGate_apply,string]
  by_cases hs : ∀ k, k ≠ i → d x k = d y k
  · rw [ite_eq_left hs,Finset.prod_eq_single i]
    · simp
    · intro j _ hj; rw [ite_eq_right hj,hs j hj,Matrix.one_apply_eq]
    · simp
  · rw [ite_eq_right hs]
    push Not at hs
    obtain ⟨j,hj,h⟩ := hs
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj,h])).symm

end Qatlib.Papers.LindbladSim16.MainResults.Native
