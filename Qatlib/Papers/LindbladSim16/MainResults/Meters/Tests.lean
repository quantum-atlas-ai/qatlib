/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Bundle
public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Result
public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Run

@[expose] public section

/-!
# Five Boolean tests control both rejection routines and the outer amplifier
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Meters

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Visible Shows Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (flip)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob)

variable {I J A : Type} {D n m q r h b a c k u v g : ℕ}

variable [DecidableEq J] [DecidableEq A] {j₀ : J} {z : A}
  {p : J → Prop} {q' : J → A → Prop} {e : J × A ↪ Reg b}

/-- The initial joint label, the blank outer and inner labels, and
both proposal acceptance bits. -/
def checks (j₀ : J) (z : A) (p : J → Prop) (q' : J → A → Prop) : Signals (J × A) :=
  {fun x => decide (x = (j₀,z)),fun x => decide (x.1 = j₀),fun x => decide (x.2 = z),
    fun x => decide (p x.1),fun x => decide (q' x.1 x.2)}

variable (hs : Shows e b (checks j₀ z p q'))

include hs

theorem tagged : Addressed.Tagged e j₀ z := by
  obtain ⟨i,_,hi⟩ := hs (fun x => decide (x = (j₀,z))) (by simp [checks])
  obtain ⟨j,_,hj⟩ := hs (fun x => decide (x.2 = z)) (by simp [checks])
  exact ⟨i,j,hi,hj⟩

variable [Fintype J] [Fintype A]

omit hs [Fintype J] [Fintype A] in
theorem prefix_flip (p : J → Prop) :
    flip p ⊗ₖ (1 : Matrix A A ℂ) = flip (fun x : J × A => p x.1) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hi : i=j <;> by_cases hx : x=y <;>
    simp [Rejection.flip,Native.mark,hi,hx]

omit hs [Fintype J] [Fintype A] in
theorem sign_eq {I : Type} [DecidableEq I] (p : I → Prop) [DecidablePred p] :
    Rejection.flip p = Native.mark (fun i => decide (p i)) := by
  unfold Rejection.flip
  apply congrArg Native.mark
  funext i
  exact Bool.eq_iff_iff.mpr (by simp)

theorem outer {U : Matrix J J ℂ} (hu : Compiles e (U ⊗ₖ (1 : Matrix A A ℂ)) u) :
    Compiles e (Rejection.step U j₀ p ⊗ₖ (1 : Matrix A A ℂ)) (3*u+2) := by
  have h₀ := (hs (fun x => decide (x.1 = j₀)) (by simp [checks])).sign_gate
  have h₁ := (hs (fun x => decide (p x.1)) (by simp [checks])).sign_gate
  rw [←sign_eq (fun x : J × A => x.1 = j₀)] at h₀
  change Compiles e (flip (fun x => p x.1)) 1 at h₁
  rw [←prefix_flip (fun j => j = j₀)] at h₀
  rw [←prefix_flip p] at h₁
  have hd := hu.adjoint (Completion.compiled_unitary hu)
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] at hd
  have hg := hu.mul (h₀.mul (hd.mul (h₁.mul hu)))
  simp only [←Matrix.mul_kronecker_mul,Matrix.one_mul] at hg
  exact Native.Compiles.increase _ hg (by omega)

theorem inner {V : J → Matrix A A ℂ} (hv : Compiles e (select V) v) :
    Compiles e (select (fun j => Rejection.step (V j) z (q' j))) (3*v+2) := by
  have h₀ := (hs (fun x => decide (x.2 = z)) (by simp [checks])).sign_gate
  have h₁ := (hs (fun x => decide (q' x.1 x.2)) (by simp [checks])).sign_gate
  refine Native.Compiles.increase _
    (Rejection.controlled z q' (a:=1) (c:=1) hv ?_ ?_) (by omega)
  · rw [Rejection.controlled_flip (fun _ x => x=z)]
    rw [sign_eq]
    exact h₀
  · rw [Rejection.controlled_flip]
    exact h₁

end Qatlib.Papers.LindbladSim16.MainResults.Meters
