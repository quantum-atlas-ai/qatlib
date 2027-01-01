/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Quarter

@[expose] public section

/-!
# Independent preparations with exact matrix and probability semantics
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Rejection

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

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob)
open scoped Classical

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {h a c : ℕ} {U : Matrix I I ℂ} {V : Matrix J J ℂ}

theorem tensor_unitary (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hv : V ∈ Matrix.unitaryGroup _ ℂ) : U ⊗ₖ V ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1
  rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,
    show Uᴴ*U=1 from hu.1,show Vᴴ*V=1 from hv.1,Matrix.one_kronecker_one]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem tensor_prob (U : Matrix I I ℂ) (V : Matrix J J ℂ) (z x : I × J) :
    prob (U ⊗ₖ V) z x = prob U z.1 x.1 * prob V z.2 x.2 := by
  simp [prob,mul_pow]

/-- A separate preparation in every slot. -/
def slots (W : Fin h → Matrix I I ℂ) : Matrix (Fin h → I) (Fin h → I) ℂ :=
  fun x y => ∏ i, W i (x i) (y i)

omit [Fintype I] [DecidableEq I] in
theorem slots_prob (W : Fin h → Matrix I I ℂ) (z x : Fin h → I) :
    prob (slots W) z x = ∏ i, prob (W i) (z i) (x i) := by
  simp [prob,slots,norm_prod,Finset.prod_pow]

theorem slots_unitary (W : Fin h → Matrix I I ℂ)
    (hw : ∀ i, W i ∈ Matrix.unitaryGroup _ ℂ) :
    slots W ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (slots W)ᴴ * slots W = 1
  ext x y
  have he : ((slots W)ᴴ * slots W) x y = ∏ i, ((W i)ᴴ * W i) (x i) (y i) := by
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum (κ:=fun _ => I)
      (fun i j => (W i)ᴴ (x i) j * W i j (y i))]
    simp [slots,Matrix.conjTranspose_apply,Finset.prod_mul_distrib]
  have hi : ∀ i, (W i)ᴴ * W i = 1 := fun i => (hw i).1
  rw [he]
  simp only [hi]
  by_cases hxy : x=y
  · subst y; simp
  · obtain ⟨i,hne⟩ := Function.ne_iff.mp hxy
    rw [Matrix.one_apply_ne hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hne)

theorem repeat_compile {e : I ↪ Reg b} (hu : Compiles e U g) (h : ℕ) :
    Compiles (Native.many e h) (slots (fun _ => U)) (h*g) := by
  induction h with
  | zero =>
    have h₀ : slots (h:=0) (fun _ => U) = 1 := by
      ext x y
      rw [Subsingleton.elim x y]
      simp [slots]
    rw [h₀,zero_mul]
    exact Native.Compiles.identity _
  | succ h ih =>
    rw [Nat.succ_mul,add_comm (h*g)]
    refine (hu.tensor ih).relabel (Fin.consEquiv (fun _ => I)) ?_ ?_
    · rintro ⟨i,x⟩
      exact Native.many_cons e i x
    · rintro ⟨i,x⟩ ⟨j,y⟩
      change slots _ (Fin.cons i x) (Fin.cons j y) = _
      simp [slots,Fin.prod_univ_succ]

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
