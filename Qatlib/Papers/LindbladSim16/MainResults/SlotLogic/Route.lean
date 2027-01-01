/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Neighborhood

@[expose] public section

/-!
# Reversible Boolean routing and digit phases
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SlotLogic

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

variable {D d m : ℕ} {v : Fin D ≃ Reg n} {U : Ω → Ports D} {P : Ω → Plane D}
  {x y : Ω × I → Fin D}

/-- Use one shared decision bit for all output coordinates. -/
theorem choose {u : Ω × I → Prop} [DecidablePred u] (hu : Has A (fun z => decide (u z)) k)
    (hx : bits (fun z => v (x z)) ⊆ A) (hy : bits (fun z => v (y z)) ⊆ A) :
    Wires.Net A (bits (fun z => v (if u z then x z else y z))) (k+n*3) := by
  let r := fun z => decide (u z)
  have hh : r ∈ A ∪ {r} := .inr rfl
  have he := Boolean.mux (e:=v) (x:=x) (y:=y) hh
    (hx.trans Set.subset_union_left) (hy.trans Set.subset_union_left)
  simpa only [r,decide_eq_true_eq] using Wires.Net.chain hu he

namespace Ready

variable (h : Ready A v U P x)
include h

theorem destination (c : Shade n) :
    Wires.Net A (bits (fun z => v (exchange (U z.1) v c (x z)))) (18*n+14) := by
  have hk := choose (u:=fun z => Back (U z.1) v c (x z)) (h.back c) h.col_bits h.input
  have ht := choose (u:=fun z => Front (U z.1) v c (x z))
    ((h.front c).from_subset Set.subset_union_left) (h.row_bits.trans Set.subset_union_left)
    (y:=fun z => if Back (U z.1) v c (x z) then backward U x z else x z)
    Set.subset_union_right
  have hs := hk.chain ht
  exact hs.increase (by omega)

/-- On an invalid row or a disabled digit the two branch choices
contribute opposite signs and cancel. -/
theorem sign (c : Shade n) (b : Bool) :
    Has A (fun z => (P z.1).flag (U z.1) v c b (x z)) (6*n+11) := by
  let a := value U x (fun ω => (P ω).enabled)
  let m := value U x (fun ω => (P ω).minus)
  let r := fun z => decide (Front (U z.1) v c (x z)) && a z
  have hr : Has A r (6*n+8) := (h.front c).binary (available h.enabled) Bool.and
  have hh := Boolean.Has.choose (p:=r) (q:=m) (r:=fun _ => b)
    (A:=A ∪ {r}) (.inr rfl) (.inl h.minus) (.inl (h.constants b))
  have hs : Has A (fun z => if r z then m z else b) (6*n+8+3) := Wires.Net.chain hr hh
  refine hs.eq fun z => ?_
  by_cases hf : Front (U z.1) v c (x z)
  · have hv : (U z.1).row (x z) = some (forward U x z) := hf.1
    simp [r,a,m,value,hv,Plane.flag,hf,forward]
  · simp [r,hf,Plane.flag]

end Ready

end Qatlib.Papers.LindbladSim16.MainResults.SlotLogic
