/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reversible conversion of row and column answers on the original oracle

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


namespace TwoSides

/-- Dropping the flag needs only the existing data wires. -/
theorem base_bits (v : Fin D ≃ Reg n) (x : Ω × I → Fin (2*D)) :
    bits (fun z => v (base (x z))) ⊆ bits (fun z => wires v (x z)) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ,funext fun z => body v (x z) i⟩

/-- Add the addressing flag to a complete reply without extra oracle calls.
The original answer bits remain available, including the validity bit. -/
theorem adapt (u : Ω → Fin D → Option (Fin D))
    (h : Net Q (bits (fun z => v (base (x z)))) B (Q.width+Q.size))
    (hb : positions v u (fun z => base (x z)) ⊆ B) :
    Net Q (bits (fun z => wires v (x z)))
      (positions (wires v) (fun ω => link (u ω)) x ∪ B) (price Q) := by
  let C := bits (fun z => wires v (x z)) ∪ B
  let leadBit := fun z => wires v (x z) 0
  let ok := fun z => (u z.1 (base (x z))).isSome
  have hv : ok ∈ B := hb (.inr rfl)
  have hc : Wires.Net C {fun z => leadBit z ^^ ok z} 1 :=
    Wires.Net.cell (p:=leadBit) (q:=ok) (.inl ⟨0,rfl⟩) (.inr hv) Bool.xor
  refine ((h.left (base_bits v x)).chain (Net.known Q hc.keep)).right ?_
  refine Set.union_subset (Set.union_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    (fun _ h => .inl (.inr h))
  · rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
      right
      exact Set.mem_singleton_iff.mpr (funext fun z => position_flag v (u z.1) (x z))
    | succ i =>
      refine .inl (.inr (hb (.inl ⟨i,?_⟩)))
      funext z
      dsimp only
      rw [body,position]
  · have he : (fun z => (link (u z.1) (x z)).isSome) = ok :=
      funext fun z => valid (u z.1) (x z)
    exact .inl (.inr (he.symm ▸ hv))

/-- Reading an extended row field uses the identical value, even on padding. -/
theorem value_eq (U : Ω → Ports D) (x : Ω × I → Fin (2*D))
    (p : Ω → Fin D → Fin D → Bool) :
    SlotLogic.value (fun ω => links (U ω)) x (fun ω i j => p ω (base i) (base j)) =
      SlotLogic.value U (fun z => base (x z)) p := by
  funext z
  cases h : (U z.1).row (base (x z)) <;> simp [SlotLogic.value,links,link,h,base_address]

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
