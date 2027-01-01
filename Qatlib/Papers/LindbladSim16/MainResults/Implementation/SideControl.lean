/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideSwitch
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Computing a conditional flag flip from the ordinary control bits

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

/-- The control field is unchanged, with the first data bit conditionally toggled. -/
def controlled (p : I → Bool) (z : I × Fin (2*D)) :=
  (z.1, if p z.1 then switch z.2 else z.2)

theorem involution (D : ℕ) (p : I → Bool) :
    Function.Involutive (controlled (D:=D) p) := by
  rintro ⟨i,x⟩
  cases h : p i <;> simp [controlled,h,twice D x]

theorem toggle_flag (v : Fin D ≃ Reg n) (i : Fin (2*D)) (t : Bool) :
    wires v (if t then switch i else i) 0 = (wires v i 0 ^^ t) := by
  obtain ⟨a,j,rfl⟩ := address_surjective i
  fin_cases a <;> cases t <;> simp [switch_address,lead,side_address]

theorem toggle_data (v : Fin D ≃ Reg n) (i : Fin (2*D)) (t : Bool) (j : Fin n) :
    wires v (if t then switch i else i) j.succ = wires v i j.succ := by
  cases t <;> simp [body,switch,base_address]

/-- The layout retains the original code, and the control test pays for one extra XOR. -/
theorem computed (ht : Test Ω d₀ (wires v) ctrl a) :
    Wires.Net (source Ω (pair d₀ (wires v).toEmbedding))
      (bits (fun z => pair d₀ (wires v).toEmbedding (controlled ctrl z.2))) (a+1) := by
  let S := source Ω (pair d₀ (wires v).toEmbedding)
  let p := fun z : Ω × I × Fin (2*D) => ctrl z.2.1
  let t := fun z : Ω × I × Fin (2*D) => wires v z.2.2 0
  have hi : bits (fun z : Ω × I × Fin (2*D) => wires v z.2.2) ⊆ S :=
    Boolean.second_bits (e:=d₀) (f:=(wires v).toEmbedding) (x:=Prod.snd) Set.subset_union_left
  have hc : Wires.Net (S ∪ {p}) {fun z => t z ^^ p z} 1 :=
    Wires.Net.cell (p:=t) (q:=p) (.inl (hi ⟨0,rfl⟩)) (.inr rfl) Bool.xor
  refine (ht.chain hc).keep.right ?_
  refine Boolean.pair_bits (x:=fun z : Ω × I × Fin (2*D) => controlled ctrl z.2) ?_ ?_
  · exact (Boolean.first_bits (e:=d₀) (f:=(wires v).toEmbedding) (x:=Prod.snd)
      Set.subset_union_left).trans Set.subset_union_left
  · rintro _ ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero =>
      right
      exact Set.mem_singleton_iff.mpr (funext fun z => toggle_flag v z.2.2 (ctrl z.2.1))
    | succ j =>
      exact .inl (hi ⟨j.succ,funext fun z => (toggle_data v z.2.2 (ctrl z.2.1) j).symm⟩)

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
