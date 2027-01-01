/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotDevice.Reading
public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Tests

@[expose] public section

/-!
# Controlled signed words directly from ordinary sparse queries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SlotDevice

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic (Net source price)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open scoped Classical

variable {D d m l : ℕ} {v : Fin D ≃ Reg n} {U : Ω → Ports D} {P : Ω → Plane D}
  {x y : Ω × I → Fin D}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {d₀ : I ↪ Reg b} {ctrl : I → Bool}

open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Access Test)

variable (v : Fin D ≃ Reg n) (F : Format J l) (T : Ω → J → Input D d) (j : J)

/-- Both required directions are ordinary full-value XOR lookups.
No oracle for a completed permutation or a normalized amplitude
is included. -/
theorem access (k : Fin d × Fin d) (s : Bool) (w : Fin (l+1)) :
    Access (device v F T) v (fun ω => ports (T ω j).slots k) (plane F T j s w) := by
  constructor
  · intro I x
    apply (QueryLogic.lookup (device v F T) (j,false,k.1) (fun z => v (x z))).right
    apply Set.union_subset
    · exact positions v F T j false k.1 x (fun ω i => row_reply (T ω j).slots i k)
    · exact Set.insert_subset (value v F T j k x s (some w))
        (Set.singleton_subset_iff.mpr (value v F T j k x s none))
  · intro I x
    apply (QueryLogic.lookup (device v F T) (j,true,k.2) (fun z => v (x z))).right
    exact positions v F T j true k.2 x (fun ω i => column_reply (T ω j).slots i k)

/-- A one-sparse summand of the signed real or imaginary digit
decomposition, before multiplication by its known scalar weight. -/
def word (k : Class d n) (s : Bool) (w : Fin (l+1)) (side : Bool) (ω : Ω) :=
  (plane F T j s w ω).word (ports (T ω j).slots k.1) v k.2 side

theorem unitary (k : Class d n) (s : Bool) (w : Fin (l+1)) (side : Bool) (ω : Ω) :
    word v F T j k s w side ω ∈ Matrix.unitaryGroup _ ℂ :=
  ((plane F T j s w ω).unitary _ _ _ _).1

/-- One fixed list for all input matrices and both accepted
and rejected controls. Ancillas are reusable between summands. -/
theorem program [Fintype I] [DecidableEq I] (ht : Test Ω d₀ v ctrl a)
    (k : Class d n) (s : Bool) (w : Fin (l+1)) (side : Bool) :
    Compiled (device v F T)
      (fun _ => pair (SlotLogic.layout (device v F T) d₀ n a) v.toEmbedding)
      (fun ω => select (fun i => if ctrl i then word v F T j k s w side ω else 1))
      (SlotLogic.cost (device v F T) b n a) :=
  (access v F T j k.1 s w).program ht k.2 side

end Qatlib.Papers.LindbladSim16.MainResults.SlotDevice
