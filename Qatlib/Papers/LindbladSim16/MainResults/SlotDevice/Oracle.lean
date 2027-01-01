/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Replies
public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Access

@[expose] public section

/-!
# Fixed-width row and column messages for sparse access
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
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Access)

/-- A response includes a validity bit, the position and two signed
components, each with a separate sign and b+1 magnitude digits.
The extra magnitude bit represents a component at the scale bound. -/
abbrev Field (n b : ℕ) := Unit ⊕ Fin n ⊕ Bool × Option (Fin (b+1))

def width (n b : ℕ) := Fintype.card (Field n b)

theorem width_eq (n b : ℕ) : width n b = n+2*b+5 := by
  simp only [width,Field,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_option]
  omega

def index (n b : ℕ) := Fintype.equivFin (Field n b)

/-- The requested precision convention may vary by operator label.
A component is selected by a bit and its sign is at index none. -/
abbrev Format (J : Type) (b : ℕ) := J → ℂ → Bool → Option (Fin (b+1)) → Bool

/-- An operator together with independently ordered slots. -/
structure Input (D d : ℕ) where
  /-- Matrix in the order of computational basis states. -/
  matrix : Operator D
  /-- Each nonzero appears once in its row and once in its column. -/
  slots : Slots d matrix

/-- The input line itself is returned on padding. A separate validity
bit prevents it from being interpreted as a diagonal entry. -/
def field (v : Fin D ≃ Reg n) (F : Format J b) (j : J) (i : Fin D)
    (a : Option (Fin D × ℂ)) : Field n b → Bool
  | .inl _ => a.isSome
  | .inr (.inl t) => v ((a.map Prod.fst).getD i) t
  | .inr (.inr (s,w)) => (a.map fun p => F j p.2 s w).getD false

/-- A fixed label, a direction and a slot designate one coherent
position/value lookup. Only its line register is variable. -/
def device (v : Fin D ≃ Reg n) (F : Format J b) (T : Ω → J → Input D d) : Device Ω where
  Kind := J × Bool × Fin d
  width := n
  size := width n b
  reply ω key x k :=
    field v F key.1 (v.symm x)
      (LocalSlots.replies (T ω key.1).slots key.2.1 (v.symm x) key.2.2)
      ((index n b).symm k)

/-- The operator data enter a full-width call with a linear reply size. -/
theorem cost (v : Fin D ≃ Reg n) (F : Format J b) (T : Ω → J → Input D d) :
    price (device v F T) = 2*n+2*b+6 := by
  change n+width n b+1 = _
  rw [width_eq]
  omega

end Qatlib.Papers.LindbladSim16.MainResults.SlotDevice
