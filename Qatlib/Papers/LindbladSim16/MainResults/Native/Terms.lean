/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Select

@[expose] public section

/-!
# Single-site product factors, phases and Gram terms for the source lists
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

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP


/-- Unitary products up to a scalar phase. The factors may be any
single-qubit unitaries, including all four Pauli choices. -/
def IsString (d : Fin D ≃ Reg n) (U : Operator D) : Prop :=
  ∃ (V : Factors n) (z : ℂ), (∀ i, V i ∈ Matrix.unitaryGroup _ ℂ) ∧
    star z * z = 1 ∧ U = z • string d V

variable {d : Fin D ≃ Reg n} {U W : Operator D}

theorem IsString.one (d : Fin D ≃ Reg n) : IsString d 1 :=
  ⟨fun _ => 1,1,fun _ => one_mem _,by simp,by rw [string_one,one_smul]⟩

theorem IsString.product {V : Factors n} (h : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ) :
    IsString d (string d V) :=
  ⟨V,1,h,by simp,by rw [one_smul]⟩

theorem IsString.mul (hu : IsString d U) (hw : IsString d W) : IsString d (U*W) := by
  obtain ⟨V,z,hv,hz,rfl⟩ := hu
  obtain ⟨Y,u,hy,ha,rfl⟩ := hw
  refine ⟨fun i => V i * Y i,z*u,fun i => mul_mem (hv i) (hy i),?_,?_⟩
  · rw [star_mul,←mul_assoc,mul_assoc (star u),hz,mul_one,ha]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,string_mul]

theorem IsString.adjoint (hu : IsString d U) : IsString d Uᴴ := by
  obtain ⟨V,z,hv,hz,rfl⟩ := hu
  exact ⟨fun i => (V i)ᴴ,star z,fun i => adjoint_unitary (hv i),
    by rw [star_star,mul_comm,hz],by rw [Matrix.conjTranspose_smul,string_adjoint]⟩

theorem IsString.phase (hu : IsString d U) (c : ℂ) : IsString d (coefficientPhase c • U) := by
  obtain ⟨V,z,hv,hz,rfl⟩ := hu
  refine ⟨V,coefficientPhase c*z,hv,?_,by rw [smul_smul]⟩
  rw [star_mul,←mul_assoc,mul_assoc (star z),coefficientPhase_unit,mul_one,hz]

/-- Hypothesis on the original Hamiltonian and jump tables only. -/
def ProductLists (d : Fin D ≃ Reg n) (L : Lists D m q) : Prop :=
  (∀ k, IsString d (L.energy.gate k)) ∧ ∀ j k, IsString d ((L.jumps j).gate k)

/-- Every branch of the actual Euler row table, including the two-term
Gram factors and zero-weight padding, is a phased product. -/
theorem ProductLists.gate {L : Lists D m q} (h : ProductLists d L)
    (j : Option (Fin m)) (a : Label m q) : IsString d (L.gate j a) := by
  rcases j with _ | j <;> rcases a with _ | k | ⟨l,s,t⟩
  · exact IsString.one _
  · exact h.1 k
  · exact (h.2 l s).adjoint.mul (h.2 l t)
  · exact IsString.one _
  · exact h.2 j k
  · exact IsString.one _

end Qatlib.Papers.LindbladSim16.MainResults.Native
