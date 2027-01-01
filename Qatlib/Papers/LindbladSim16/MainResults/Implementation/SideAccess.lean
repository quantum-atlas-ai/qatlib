/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SidePositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-bit extension using the unmodified slot and value device

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)
open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Access Test positions)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair)
variable {Ω I J : Type} {Q : Device Ω} {v : Fin D ≃ Reg n}
  {U : Ω → Ports D} {P : Ω → Plane D} {x : Ω × I → Fin (2*D)}
  {S B : Signals (Ω × I)} {g k a : ℕ}
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Format Input device plane)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable {d₀ : I ↪ Reg b} {ctrl : I → Bool}


namespace TwoSides

variable (v : Fin D ≃ Reg n) (F : Format J l) (T : Ω → J → Input D d) (j : J)

/-- The charged response always includes the validity bit. -/
theorem nonempty : 0 < (device v F T).size := by
  change 0 < SlotDevice.width n l
  rw [SlotDevice.width_eq]
  omega

/-- A doubled address uses the original device, whose line register still has length n.
Even on an invalid slot the output position and both returned values are defined. -/
theorem access (k : Fin d × Fin d) (s : Bool) (w : Fin (l+1)) :
    Access (device v F T) (wires v) (fun ω => links (ports (T ω j).slots k))
      (fun ω => paint (plane F T j s w ω)) := by
  let Q := device v F T
  let U := fun ω => ports (T ω j).slots k
  let P := plane F T j s w
  constructor
  · intro I x
    let y := fun z => base (x z)
    have h := compact Q (nonempty v F T) (j,false,k.1) (fun z => v (y z))
    have hp : positions v (fun ω => (U ω).row) y ⊆
        bits (SlotDevice.answers v F T j false k.1 y) :=
      SlotDevice.positions v F T j false k.1 y (fun ω i => row_reply (T ω j).slots i k)
    refine (adapt (v:=v) (x:=x) (fun ω => (U ω).row) h hp).right ?_
    apply Set.union_subset Set.subset_union_left
    refine Set.Subset.trans ?_ Set.subset_union_right
    apply Set.insert_subset
    · rw [show (fun ω => (paint (P ω)).enabled) =
        (fun ω i r => (P ω).enabled (base i) (base r)) from rfl,value_eq]
      exact SlotDevice.value v F T j k y s (some w)
    · apply Set.singleton_subset_iff.mpr
      rw [show (fun ω => (paint (P ω)).minus) =
        (fun ω i r => (P ω).minus (base i) (base r)) from rfl,value_eq]
      exact SlotDevice.value v F T j k y s none
  · intro I x
    let y := fun z => base (x z)
    have h := compact Q (nonempty v F T) (j,true,k.2) (fun z => v (y z))
    have hp : positions v (fun ω => (U ω).col) y ⊆
        bits (SlotDevice.answers v F T j true k.2 y) :=
      SlotDevice.positions v F T j true k.2 y (fun ω i => column_reply (T ω j).slots i k)
    exact (adapt (v:=v) (x:=x) (fun ω => (U ω).col) h hp).right Set.subset_union_left

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
