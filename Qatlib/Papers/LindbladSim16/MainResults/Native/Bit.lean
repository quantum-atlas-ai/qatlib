/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Joined

@[expose] public section

/-!
# Exposing a chosen data bit while holding its spectators fixed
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

/-- All data bits except the target. -/
abbrev Rest (i : Fin n) := {j : Fin n // j ≠ i} → Bool

/-- A single Boolean stored on one physical wire. -/
def digit : Bool ↪ Reg 1 :=
  ⟨fun a _ => a,fun _ _ h => congrFun h 0⟩

variable (i : Fin n)

/-- Reassemble a full basis label from its target bit and spectators. -/
def joinBit (z : Rest i) (a : Bool) : Reg n :=
  fun j => if h : j = i then a else z ⟨j,h⟩

theorem joinBit_at (z : Rest i) (a : Bool) : joinBit i z a i = a := by simp [joinBit]

theorem joinBit_other (z : Rest i) (a : Bool) (j : Fin n) (h : j ≠ i) :
    joinBit i z a j = z ⟨j,h⟩ := by simp [joinBit,h]

theorem joinBit_same (z w : Rest i) (a c : Bool) :
    (∀ j : Fin n, j ≠ i → joinBit i z a j = joinBit i w c j) ↔ z = w := by
  constructor
  · intro h
    funext j
    simpa [joinBit,j.property] using h j j.property
  · rintro rfl j hj
    simp [joinBit,hj]

/-- Physical wire for the logical one-bit register. -/
def targetWire : Fin 1 ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩

/-- Insert the selected target into its original position. -/
def targetBit (z : Rest i) : Reg 1 ↪ Reg n :=
  ⟨fun a => joinBit i z (a 0),by
    intro a b h
    funext j
    have he := congrFun h i
    rw [Subsingleton.elim j (0:Fin 1)]
    simpa only [joinBit_at] using he⟩

theorem target_place (z : Rest i) : Placement (targetWire i) (targetBit i z) := by
  constructor
  · intro x j
    rw [Subsingleton.elim j (0:Fin 1)]
    exact joinBit_at _ _ _
  · intro x j a
    rw [Subsingleton.elim j (0:Fin 1)]
    funext k
    change joinBit i z (Function.update x 0 a 0) k = Function.update (joinBit i z (x 0)) i a k
    by_cases h : k = i
    · subst k
      simp only [Function.update_self,joinBit_at]
    · rw [Function.update_self,Function.update_of_ne h,joinBit_other _ _ _ k h,
        joinBit_other _ _ _ k h]

/-- Logical ordering for the LCU register, the target and the remaining
data wires. -/
def focus (J : Type) (d : Fin D ≃ Reg n) : Rest i × (J × Bool) ≃ J × Fin D where
  toFun x := (x.2.1,d.symm (joinBit i x.1 x.2.2))
  invFun y := (fun k => d y.2 k,(y.1,d y.2 i))
  left_inv := by
    rintro ⟨z,j,a⟩
    simp only [Equiv.apply_symm_apply,joinBit_at]
    congr 1
    funext k
    exact joinBit_other _ _ _ _ k.property
  right_inv := by
    rintro ⟨j,x⟩
    refine Prod.ext ?_ ?_
    · rfl
    change d.symm (joinBit i (fun k => d x k) (d x i)) = x
    apply d.injective
    rw [Equiv.apply_symm_apply]
    funext k
    by_cases h : k = i <;> simp [joinBit,h]

end Qatlib.Papers.LindbladSim16.MainResults.Native
