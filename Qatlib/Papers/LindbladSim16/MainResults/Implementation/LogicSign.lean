/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicClean
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Turning Boolean truth tables into clean phase gates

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

/-- Price of one table circuit, including the two constant positions, clean workspace,
forward computation, one phase gate and reversed computation. -/
def bill (k : ℕ) := 2+k+(2*(cellPrice*k)+1)

/-- A uniform coefficient for the gate bound. -/
def factor := 43+80*cellPrice

/-- At the Boolean interface the same circuit can use any labeling of the data basis. -/
theorem compiled (d : Fin D ≃ Reg n) (p : Fin D → Bool)
    (h : Has (source d.toEmbedding) p k) :
    Compiles (pad d.toEmbedding k) (Native.mark p) (2*(cellPrice*k)+1) := by
  obtain ⟨f,hf,hs⟩ := Net.execute h
  exact hf.around (hs p rfl).sign_gate

/-- An ordinary implementation with all data wires preserved, even when the bit
function is a completely unstructured table. -/
theorem phase_program (d : Fin D ≃ Reg n) :
    ∃ k, (n+1)*k ≤ 40*2^n ∧
    ∀ (p : Fin D → Bool) (T : Module.End ℂ (Operator D)),
      (∀ X, T X = Native.mark p * X * (Native.mark p)ᴴ) →
      Native.Realized d (2+k) T (bill k) := by
  obtain ⟨k,hk,h⟩ := boolean_size d.toEmbedding
  refine ⟨k,hk,fun p T ht => clean d T ht (compiled d p ?_)⟩
  exact (h (p ∘ d.symm)).eq (fun i => by simp)

/-- Work bits obey the same asymptotic budget as gates. -/
theorem work_bound (h : (n+1)*k ≤ 40*2^n) : (n+1)*(2+k) ≤ 42*2^n := by
  have ht := Nat.lt_two_pow_self (n:=n)
  rw [mul_add]
  omega

/-- The explicit bound with a constant independent of both the table and its size. -/
theorem gate_bound (h : (n+1)*k ≤ 40*2^n) : (n+1)*bill k ≤ factor*2^n := by
  have ht := Nat.lt_two_pow_self (n:=n)
  have he := Nat.mul_le_mul_left (2*cellPrice) h
  unfold factor bill
  nlinarith only [ht,h,he]

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
