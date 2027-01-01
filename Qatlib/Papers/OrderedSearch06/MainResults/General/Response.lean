/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Classification
public import Qatlib.Papers.OrderedSearch06.MainResults.General.Simulation
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The comparison bound also applies to a Boolean response register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

variable [NeZero n]

/-- A disabled response wire uses the known right sentinel, so this
address implements a controlled phase without a second comparison. -/
def address (a : ι → Fin n) (p : ι × Bool) : Fin n :=
  if p.2 then a p.1 else ⟨n-1,by have := NeZero.pos n;omega⟩

/-- Exactly the sign needed on each of the response wire's two modes. -/
theorem response_sign (a : ι → Fin n) (i : ι) (b : Bool) (j : Fin n) :
    sign (address a (i,b)) j = if b && decide (a i < j) then -1 else 1 := by
  cases b
  · simp only [address,sign,ite_false,Bool.false_and,Bool.false_eq_true,Fin.lt_def]
    rw [ite_eq_right (by omega : ¬ n-1 < j.val)]
  · simp [address,sign]

variable [DecidableEq ι]

/-- A Hadamard on only the response wire. -/
def responseGate (ι : Type*) [DecidableEq ι] : Matrix (ι × Bool) (ι × Bool) ℂ :=
  TensorGate 1 Hadamard

variable [Fintype ι]

/-- The response-wire transformation preserves the input norm. -/
theorem response_unitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    responseGate ι ∈ Matrix.unitaryGroup (ι × Bool) ℂ :=
  tensorGate_unitary (Submonoid.one_mem _) hadamard_unitary

/-- Componentwise response transformation on a potentially entangled input. -/
theorem response_apply (ψ : QState (ι × Bool)) (i : ι) (b : Bool) :
    ApplyGate (responseGate ι) ψ (i,b) =
      Hadamard b true * ψ (i,true) + Hadamard b false * ψ (i,false) := by
  simp [ApplyGate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    responseGate,tensorGate_apply,Matrix.one_apply,ite_mul]

/-- The ordinary XOR query becomes a phase comparison after changing
the response basis. No clean ancilla is assumed. -/
theorem conjugate (a : ι → Fin n) (j : Fin n) (ψ : QState (ι × Bool)) :
    ApplyGate (responseGate ι) (ApplyGate (BitOracleOn (fun i => decide (a i < j))) ψ) =
    ApplyGate (oracle (address a) (fun _ => 1) j) (ApplyGate (responseGate ι) ψ) := by
  funext p
  obtain ⟨i,b⟩ := p
  rw [response_apply,oracle,applyGate_diagonal]
  simp only [response_sign,one_mul,response_apply,applyGate_bitOracleOn,BitFlip]
  cases b <;> by_cases ht : a i < j <;> simp [ht,Hadamard]
  ring

/-- The two fixed response gates convert the diagonal query back to
the bit query on every state. -/
theorem response (a : ι → Fin n) (j : Fin n) (ψ : QState (ι × Bool)) :
    ApplyGate (responseGate ι)
      (ApplyGate (oracle (address a) (fun _ => 1) j) (ApplyGate (responseGate ι) ψ)) =
    ApplyGate (BitOracleOn (fun i => decide (a i < j))) ψ := by
  rw [← conjugate,← applyGate_mul,responseGate,tensorGate_mul,hadamard_mul_self,
    Matrix.one_mul,tensorGate_one,applyGate_one]

end Qatlib.Papers.OrderedSearch06.MainResults.General
