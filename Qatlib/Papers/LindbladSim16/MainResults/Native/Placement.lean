/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Word

@[expose] public section

/-!
# Exact placement of a native circuit on a subset of wires

A placement preserves every update of a selected bit. One physical word
acts correctly for every assignment of the spectator bits, so no change
of basis on the surrounding register is charged as a free operation.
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

/-- Readdressing the input register inside a larger one. -/
structure Placement (w : Fin n ↪ Fin N) (f : Reg n ↪ Reg N) : Prop where
  /-- Each bit has its declared value. -/
  read : ∀ x i, f x (w i) = x i
  /-- Updating a bit leaves all other bits unchanged. -/
  update : ∀ x i b, f (Function.update x i b) = Function.update (f x) (w i) b

variable (w : Fin n ↪ Fin N)

/-- Change the wire addresses of a single gate. -/
def route : ReflectionGate n → ReflectionGate N
  | .inl (i,A) => .inl (w i,A)
  | .inr (i,j) => .inr (w i,w j)

theorem route_legal {g : ReflectionGate n} (h : reflectionGateLegal g) :
    reflectionGateLegal (route w g) := by
  rcases g with ⟨i,A⟩ | ⟨i,j⟩
  · exact h
  · exact w.injective.ne h

theorem routed_legal {gs : List (ReflectionGate n)} (h : reflectionLegal gs) :
    reflectionLegal (gs.map (route w)) := by
  intro a ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  exact route_legal _ (h g hg)

theorem pack_ket [Fintype I] [DecidableEq I] (e : I ↪ Reg n) (i : I) :
    pack e *ᵥ Ket i = Ket (e i) := by
  funext x
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,pack]

variable {w} {f : Reg n ↪ Reg N}

theorem Placement.gate (p : Placement w f) {a : ReflectionGate n}
    (ha : reflectionGateLegal a) :
    reflectionGateMatrix (route w a) * pack f = pack f * reflectionGateMatrix a := by
  have h (x : Reg n) : ApplyGate (reflectionGateMatrix (route w a)) (Ket (f x)) =
      pack f *ᵥ ApplyGate (reflectionGateMatrix a) (Ket x) := by
    rcases a with ⟨i,A⟩ | ⟨i,j⟩
    · rw [route,reflectionGateMatrix,reflectionGateMatrix,applyGate_wireGate_ket,
        applyGate_wireGate_ket,p.read,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        pack_ket,pack_ket,p.update,p.update]
    · rw [route,reflectionGateMatrix,reflectionGateMatrix,
        applyGate_cnotGate_ket _ _ _ (w.injective.ne ha),
        applyGate_cnotGate_ket _ _ _ ha,p.read,p.read,pack_ket,p.update]
  ext y x
  have hh := h x
  rw [←pack_ket f,ApplyGate,ApplyGate,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at hh
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun hh y

theorem Placement.program (p : Placement w f) {gs : List (ReflectionGate n)}
    (h : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (route w)) * pack f =
      pack f * reflectionProgramMatrix gs := by
  induction gs with
  | nil => simp [reflectionProgramMatrix]
  | cons g gs ih =>
    have hg := h g List.mem_cons_self
    have hl : reflectionLegal gs := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [List.map_cons,reflectionProgramMatrix,reflectionProgramMatrix,Matrix.mul_assoc,p.gate hg,
      ←Matrix.mul_assoc,ih hl,Matrix.mul_assoc]

end Qatlib.Papers.LindbladSim16.MainResults.Native
