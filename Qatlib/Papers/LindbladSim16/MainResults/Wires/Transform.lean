/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Insert

@[expose] public section

/-!
# Changing a binary subspace by an ordinary gate list
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Wires

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native

variable {I J K : Type} {a b c g h k n s t : ℕ}

/-- The state labels are preserved while their physical representations
change. Every auxiliary bit remains in the same register. -/
def Moves (e f : I ↪ Reg n) (g : ℕ) :=
  ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧ gs.length ≤ g ∧
    reflectionProgramMatrix gs * pack e = pack f

variable {e f d : I ↪ Reg n}

theorem Moves.self (e : I ↪ Reg n) : Moves e e 0 :=
  ⟨[],by simp [reflectionLegal],le_rfl,by simp [reflectionProgramMatrix]⟩

theorem Moves.mono (he : Moves e f g) (hg : g ≤ h) : Moves e f h := by
  obtain ⟨gs,hl,hg',ha⟩ := he
  exact ⟨gs,hl,hg'.trans hg,ha⟩

theorem Moves.trans (he : Moves e f g) (hf : Moves f d h) : Moves e d (g+h) := by
  obtain ⟨gs,hl,hg,ha⟩ := he
  obtain ⟨ks,hk,hs,hb⟩ := hf
  refine ⟨gs++ks,(reflectionLegal_append _ _).mpr ⟨hl,hk⟩,by simp; omega,?_⟩
  rw [reflectionProgramMatrix_append,Matrix.mul_assoc,ha,hb]

theorem Moves.symm (he : Moves e f g) : Moves f e g := by
  obtain ⟨gs,hl,hg,ha⟩ := he
  have hu : (reflectionProgramMatrix gs)ᴴ * reflectionProgramMatrix gs = 1 :=
    (reflectionProgramMatrix_unitary _ hl).1
  refine ⟨reflectionAdjoint gs,reflectionAdjoint_legal _ hl,by simpa using hg,?_⟩
  rw [reflectionAdjoint_matrix _ hl,←ha,←Matrix.mul_assoc,hu,Matrix.one_mul]

theorem Moves.place {w : Fin n ↪ Fin b} {P : Reg n ↪ Reg b} (he : Moves e f g)
    (hp : Placement w P) : Moves (e.trans P) (f.trans P) g := by
  obtain ⟨gs,hl,hg,ha⟩ := he
  refine ⟨gs.map (route w),routed_legal _ hl,by simpa using hg,?_⟩
  rw [←pack_trans,←Matrix.mul_assoc,hp.program hl,Matrix.mul_assoc,ha,pack_trans]

/-- Compute a new set of controls, run an exact program on those
controls and undo the computation including all intermediate bits. -/
theorem Moves.around [Fintype I] {U : Matrix I I ℂ} (he : Moves e f g)
    (hc : Compiles f U h) : Compiles e U (2*g+h) := by
  obtain ⟨ks,hk,hs,hb⟩ := he.symm
  obtain ⟨gs,hl,hg,ha⟩ := he
  obtain ⟨us,hu,hv,hd⟩ := hc
  refine ⟨gs++us++ks,(reflectionLegal_append _ _).mpr
    ⟨(reflectionLegal_append _ _).mpr ⟨hl,hu⟩,hk⟩,by simp; omega,?_⟩
  rw [reflectionProgramMatrix_append,reflectionProgramMatrix_append,Matrix.mul_assoc,
    Matrix.mul_assoc,ha,hd,←Matrix.mul_assoc,hb]

/-- Lift a logical gate through a fixed spectator embedding. -/
theorem place [Fintype I] {U : Matrix I I ℂ} {w : Fin n ↪ Fin b} {P : Reg n ↪ Reg b}
    (hc : Compiles e U g) (hp : Placement w P) : Compiles (e.trans P) U g := by
  obtain ⟨gs,hl,hg,ha⟩ := hc
  refine ⟨gs.map (route w),routed_legal _ hl,by simpa using hg,?_⟩
  rw [←pack_trans,←Matrix.mul_assoc,hp.program hl,Matrix.mul_assoc,ha,Matrix.mul_assoc]

end Qatlib.Papers.LindbladSim16.MainResults.Wires
