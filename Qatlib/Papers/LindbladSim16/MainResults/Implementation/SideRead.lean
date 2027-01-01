/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SidePorts
public import Qatlib.Papers.LindbladSim16.MainResults.SlotDevice.Access
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accounting for the extra flag in a full-width reversible lookup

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

/-- When the reply has a validity bit, the allocated reply cells alone cover the
single XOR call. This tightens QueryLogic.lookup by one cell and leaves room
for the direction bit without changing the original oracle or the call cost. -/
theorem compact (Q : Device Ω) (h : 0 < Q.size) (l : Q.Kind) (x : Ω × I → Reg Q.width) :
    Net Q (bits x) (bits (reply Q l x)) (Q.width + Q.size) := by
  intro n a e ha hn he hs
  have h₁ : a+Q.width ≤ n := by omega
  have h₂ : a+Q.width+Q.size ≤ n := by omega
  let c : Call Q n := ⟨l,block h₁,block h₂,fun i j h => by
    have hij := congrArg Fin.val h
    rw [block_index,block_index] at hij
    omega⟩
  obtain ⟨f,hf,hk,hc,hx⟩ := copy Q ha h₁ he hs
  let z := fun ω => (f ω).trans (c.undo ω).toPerm.toEmbedding
  have hz : Moves Q f z 1 := Moves.query c f
  have cost : cellPrice*Q.width+1 ≤ cellPrice*(Q.width+Q.size) := by
    rw [mul_add]
    exact Nat.add_le_add_left (Nat.mul_pos (by decide : 0 < cellPrice) h) _
  have interval (j : Fin Q.size) :
      a+Q.width ≤ (c.target j).val ∧ (c.target j).val < a+(Q.width+Q.size) := by
    change a+Q.width ≤ (block h₂ j).val ∧ (block h₂ j).val < _
    rw [block_index]
    omega
  refine ⟨z,(hf.trans hz).mono cost,?_,?_,?_⟩
  · intro i hi ω u
    have ho : ¬∃ j, c.target j = i := by
      rintro ⟨j,rfl⟩
      have := (interval j).1
      omega
    exact (c.away ω (f ω u) ho).trans (hk i hi ω u)
  · intro ω i hi u
    have ho : ¬∃ j, c.target j = i := by
      rintro ⟨j,rfl⟩
      exact (not_lt_of_ge hi) (interval j).2
    exact (c.away ω (f ω u) ho).trans (hc ω i (by omega) u)
  · rintro _ ⟨j,rfl⟩
    refine ⟨c.target j,(interval j).2,fun ω u => ?_⟩
    change c.act ω (f ω u) (c.target j) = Q.reply ω l (x (ω,u)) j
    have hd : (fun i => f ω u (c.line i)) = x (ω,u) := funext (hx ω u)
    rw [Call.output,hc ω _ (interval j).1,hd,Bool.false_xor]

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
