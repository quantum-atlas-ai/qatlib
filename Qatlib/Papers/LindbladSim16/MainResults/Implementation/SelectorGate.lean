/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicSign
public import Qatlib.Papers.LindbladSim16.MainResults.NamedGates.Tables
public import Qatlib.Papers.LindbladSim16.MainResults.Selector.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ordinary circuits for all sign selectors in every fixed code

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
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.Selector
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
variable {W : Type} [Fintype W] [DecidableEq W]


namespace TableLogic

/-- One work-register size and one gate price suffice for all sign functions
on the same set of wires. -/
theorem signs_uniform (W : Type) [Fintype W] [DecidableEq W] :
    ∃ w G : ℕ, (Fintype.card W+1)*w ≤ 42*2^Fintype.card W ∧
      (Fintype.card W+1)*G ≤ factor*2^Fintype.card W ∧
      ∀ (p : Fin (dim W) → Bool) (T : Module.End ℂ (Operator (dim W))),
        (∀ X, T X = Native.mark p * X * (Native.mark p)ᴴ) →
        ∃ g ≤ G, ∃ u : Program W (Fin w) g, (realize u).map = T := by
  obtain ⟨k,hk,h⟩ := phase_program (data W)
  exact ⟨2+k,bill k,work_bound hk,gate_bound hk,fun p T ht =>
    NamedGates.count (by omega) (h p T ht)⟩

/-- Every diagonal character used by the addressed I/Z table is a sign gate. -/
theorem selector_phase (e : Code n) (f : Table n) :
    ∃ p, lookup e f = Native.mark p := by
  let v (i : Fin (dim (Sites n))) :=
    character ((basis Unit).symm (e.symm i).2) (signs f (e.symm i).1)
  refine ⟨fun i => decide (v i = -1),?_⟩
  rw [Selector.diagonal,Native.mark]
  congr 1
  funext i
  have h : |v i| = 1 := character_abs _ _
  change (v i:ℂ) = Native.sign (decide (v i = -1))
  rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp h with h|h <;>
    norm_num [Native.sign,h]

/-- The address and system remain part of the coherent output. The same
work size and gate allowance serve all codes e and all input tables f. -/
theorem selector_upper (n : ℕ) :
    ∃ w G : ℕ, (n+1)*w ≤ 84*2^n ∧ (n+1)*G ≤ (2*factor)*2^n ∧
      ∀ (e : Code n) (f : Table n), ∃ g ≤ G, ∃ u : Program (Sites n) (Fin w) g,
        (realize u).map = action e f := by
  obtain ⟨w,G,hw,hg,h⟩ := signs_uniform (Sites n)
  rw [Fintype.card_option,Fintype.card_fin,pow_succ] at hw hg
  refine ⟨w,G,(Nat.mul_le_mul_right w (Nat.le_succ _)).trans (hw.trans_eq (by ring)),
    (Nat.mul_le_mul_right G (Nat.le_succ _)).trans (hg.trans_eq (by ring)),?_⟩
  intro e f
  obtain ⟨p,hp⟩ := selector_phase e f
  exact h p _ (fun X => by rw [action_apply,hp])

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
