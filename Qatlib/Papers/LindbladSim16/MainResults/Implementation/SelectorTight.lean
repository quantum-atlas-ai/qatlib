/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SelectorGate
public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp ordinary gate order for the one-qubit I/Z multiplexor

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

/-- At each size and in each fixed address code, a single hard table forces a lower
bound even with unrestricted finite clean workspace and error one quarter. -/
theorem selector_lower (e : Code n) :
    ∃ f : Table n, ∀ (A : Type) [Fintype A] [DecidableEq A]
      (g : ℕ) (u : Program (Sites n) A g),
      finiteDiamondNorm ((realize u).map - action e f) ≤ ENNReal.ofReal (1/4) →
      2^n ≤ (548+66*n)*g := by
  have hw : Fintype.card (Sites n) ≤ 2^n := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact Nat.lt_two_pow_self
  obtain ⟨f,hf⟩ := Selector.unavailable (W:=Sites n)
    (P:=fun f V => finiteDiamondNorm (V - action e f) ≤ ENNReal.ofReal (1/4))
    hw (TableSplit.below n) (Selector.separated e)
  refine ⟨f,?_⟩
  intro A _ _ g u hp
  by_contra! h
  exact hf A g u (TableSplit.maximal h) hp

/-- Matching bounds for the same full output channel on the address and target.
This comparison uses m = 2^n rows and one Pauli per row. The upper bound is exact
and the lower bound persists at constant error. -/
theorem selector_order (n : ℕ) :
    (∃ w G : ℕ, (n+1)*w ≤ 84*2^n ∧ (n+1)*G ≤ (2*factor)*2^n ∧
      ∀ (e : Code n) (f : Table n), ∃ g ≤ G, ∃ u : Program (Sites n) (Fin w) g,
        (realize u).map = action e f) ∧
    ∀ e : Code n, ∃ f : Table n, ∀ (A : Type) [Fintype A] [DecidableEq A]
      (g : ℕ) (u : Program (Sites n) A g),
      finiteDiamondNorm ((realize u).map - action e f) ≤ ENNReal.ofReal (1/4) →
      2^n ≤ 548*(n+1)*g := by
  refine ⟨selector_upper n,fun e => ?_⟩
  obtain ⟨f,hf⟩ := selector_lower e
  refine ⟨f,?_⟩
  intro A _ _ g u hp
  exact (hf A g u hp).trans (Nat.mul_le_mul_right _ (by omega))

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
