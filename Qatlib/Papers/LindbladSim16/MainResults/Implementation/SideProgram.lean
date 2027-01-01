/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideToggle
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideAccess
public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Conditioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlled sparse plane words from the original position and value queries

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

/-- The implemented two-sided gate for one pair of slots and one field of the reply. -/
def gate (v : Fin D ≃ Reg n) (F : Format J l) (T : Ω → J → Input D d) (j : J)
    (k : Fin d × Fin d) (s : Bool) (i : Fin (l+1)) (r : Bool) (ω : Ω) :=
  word v (ports (T ω j).slots k) (plane F T j s i ω) r

/-- Two ordinary compiled words on identical registers: the input bit flip,
then the signed swap. The oracle sees no additional label or line bit. -/
theorem program [Fintype I] [DecidableEq I] (v : Fin D ≃ Reg n)
    (F : Format J l) (T : Ω → J → Input D d) (j : J)
    (ht : Test Ω d₀ (wires v) ctrl a) (k : Fin d × Fin d)
    (s : Bool) (i : Fin (l+1)) (r : Bool) :
    let Q := device v F T
    Compiled Q (fun _ => pair (SlotLogic.layout Q d₀ (n+1) a) (wires v).toEmbedding)
      (fun ω => select (fun u => if ctrl u then gate v F T j k s i r ω else 1))
      (2*SlotLogic.cost Q b (n+1) a) := by
  intro Q
  have h : QuerySelector.Conditioned Q (wires v) d₀ ctrl a
      (fun ω => (paint (plane F T j s i ω)).word (links (ports (T ω j).slots k))
        (wires v) (color n) r) (SlotLogic.cost Q b (n+1) a) :=
    (access v F T j k s i).program ht (color n) r
  have h₀ : QuerySelector.Conditioned Q (wires v) d₀ ctrl a
      (fun _ => permMatrix (switch (D:=D))) (SlotLogic.cost Q b (n+1) a) :=
    toggle_program Q ht
  rw [two_mul (SlotLogic.cost Q b (n+1) a)]
  exact h.mul h₀

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
