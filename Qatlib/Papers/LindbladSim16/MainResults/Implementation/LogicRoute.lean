/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicFan
public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Sign
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Relabel
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Discard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed assignment of Boolean scratch and data wires

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults.Wires
open Qatlib.Papers.LindbladSim16.MainResults.Boolean
open scoped Classical
variable {I J : Type} {A B : Signals I} {n p a b k : ℕ}
open Matrix
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
variable {c D g : ℕ}


namespace TableLogic

/-- Three adjacent wire intervals, grouped so the last two can be exchanged. -/
def triple (a b c : ℕ) : Fin a ⊕ (Fin b ⊕ Fin c) ≃ Fin (a+b+c) :=
  (Equiv.sumAssoc (Fin a) (Fin b) (Fin c)).symm.trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)

/-- Data and scratch change their declared wire labels, keeping the constants first. -/
def order (a b c : ℕ) : Fin (a+b+c) ≃ Fin (a+c+b) :=
  (triple a b c).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (triple a c b))

/-- Push a bit record forward along a permutation of its wire names. -/
def byWire (w : Fin n ≃ Fin b) : Reg n ≃ Reg b := Equiv.arrowCongr w (Equiv.refl Bool)

theorem by_wire_read (w : Fin n ≃ Fin b) (x : Reg n) (i : Fin n) :
    byWire w x (w i) = x i := by
  change x (w.symm (w i)) = x i
  rw [w.symm_apply_apply]

/-- A change of physical labels transports all gates with exactly their original cost. -/
theorem placed (w : Fin n ≃ Fin b) :
    Placement w.toEmbedding (byWire w).toEmbedding := by
  refine ⟨by_wire_read w,?_⟩
  intro x i r
  funext j
  obtain ⟨j,rfl⟩ := w.surjective j
  simp only [Equiv.toEmbedding_apply,by_wire_read]
  by_cases h : j = i
  · subst j
    simp
  · rw [Function.update_of_ne h,Function.update_of_ne (w.injective.ne h),by_wire_read]

/-- Concatenate three records in the order of the compiler. -/
def arrange (x : Reg a) (y : Reg b) (z : Reg c) : Reg (a+b+c) :=
  (regAppendEquiv (a+b) c).symm ((regAppendEquiv a b).symm (x,y),z)

/-- The physical placement leaves the system at the final data positions. -/
theorem change_order (x : Reg a) (y : Reg b) (z : Reg c) :
    byWire (order a b c) (arrange x y z) = arrange x z y := by
  funext i
  obtain ⟨j,rfl⟩ := (order a b c).surjective i
  rw [by_wire_read]
  obtain ⟨j,rfl⟩ := (triple a b c).surjective j
  rw [order,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases j with i | (i | i)
  · change arrange x y z ((i.castAdd b).castAdd c) = arrange x z y ((i.castAdd c).castAdd b)
    rw [arrange,arrange,prefix_read,prefix_read,prefix_read,prefix_read]
  · change arrange x y z ((Fin.natAdd a i).castAdd c) = arrange x z y (Fin.natAdd (a+c) i)
    rw [arrange,arrange,prefix_read,suffix_read,suffix_read]
  · change arrange x y z (Fin.natAdd (a+b) i) = arrange x z y ((Fin.natAdd a i).castAdd b)
    rw [arrange,arrange,suffix_read,prefix_read,suffix_read]

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
