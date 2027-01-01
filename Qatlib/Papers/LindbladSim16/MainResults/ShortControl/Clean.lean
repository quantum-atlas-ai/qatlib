/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Sign
public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.All
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Initialize

@[expose] public section

/-!
# Zero-initialized scratch bits for reversible control tests
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ShortControl

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Wires
  (Moves source cellPrice Visible pad)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean
  (Has constants equals)

variable {I J : Type} {b c n k g D m q r h : ℕ}

/-- Two zero bits before the control, then a clean bit for each
Boolean operation. The input bits are left in their original order. -/
def clean (e : I ↪ Reg b) (k : ℕ) : I ↪ Reg (2+b+k) :=
  (e.trans (suffix b (fun _ : Fin 2 => false))).trans
    (prefixBits (2+b) (fun _ => false))

private theorem prepare (e : I ↪ Reg b) :
    Moves (e.trans (suffix b (fun _ : Fin 2 => false)))
      (e.trans (suffix b ![false,true])) 2 := by
  let d := (Fintype.equivFin (Reg b)).symm
  obtain ⟨gs,hl,hg,ha⟩ := initial_word d ![false,true]
  refine ⟨gs,hl,hg,?_⟩
  ext x i
  have hv := congrFun (ha (d.symm (e i))) x
  simp [layout,Matrix.mulVec,dotProduct,
    Qatlib.Foundations.PureStateMath.Ket] at hv
  rw [packed_column]
  exact hv

theorem clean_to_pad (e : I ↪ Reg b) (k : ℕ) :
    Moves (clean e k) (pad e k) 2 :=
  (prepare e).place (prefix_place _ _)

variable {e f : I ↪ Reg b}

/-- Moving a control record does not touch any of the data wires.
The same gate list works coherently for every data input. -/
theorem spectator (he : Moves e f g) (d : J ↪ Reg n) :
    Moves (pair e d) (pair f d) g := by
  obtain ⟨gs,hl,hg,ha⟩ := he
  refine ⟨gs.map (route (Fin.castAddEmb n)),routed_legal _ hl,by simpa using hg,?_⟩
  ext x ⟨i,j⟩
  let p := prefixBits b (d j)
  have hp : Placement (Fin.castAddEmb n) p := prefix_place _ _
  have hu : reflectionProgramMatrix (gs.map (route (Fin.castAddEmb n))) *
      pack (e.trans p) = pack (f.trans p) := by
    rw [←pack_trans,←Matrix.mul_assoc,hp.program hl,Matrix.mul_assoc,ha,pack_trans]
  rw [packed_column]
  have hv := congrArg (fun M : Matrix (Reg (b+n)) I ℂ => M x i) hu
  rw [packed_column] at hv
  exact hv

end Qatlib.Papers.LindbladSim16.MainResults.ShortControl
