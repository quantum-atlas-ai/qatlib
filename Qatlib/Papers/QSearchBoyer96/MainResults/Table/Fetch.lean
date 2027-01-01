/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Concepts.Dynamics.Evolution.SparseEvo.RowOracle.FiniteRegisterAccess

@[expose] public section

/-!
# From a reversible data-table access to a clean marking query
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}


/-- A value lookup acts by XOR on the work register, even before the work
register is clean. It is its own inverse. -/
def fetch (T : I → BitVec b) : Matrix (I × BitVec b) (I × BitVec b) ℂ :=
  permMatrix (xorLookup T)

/-- Arbitrary data word contents are allowed. -/
theorem fetch_unitary (T : I → BitVec b) : fetch T ∈ Matrix.unitaryGroup _ ℂ :=
  permMatrix_unitary (xor_lookup_twice T)

/-- Action on an arbitrary superposition of query addresses and values. -/
theorem fetched (T : I → BitVec b) (ψ : QState (I × BitVec b)) (i : I) (w : BitVec b) :
    ApplyGate (fetch T) ψ (i,w) = ψ (i,w ^^^ T i) :=
  applyGate_permMatrix (xor_lookup_twice T) ψ (i,w)

/-- Append a single clean b-bit register to all old amplitudes. -/
def clean (b : ℕ) (ψ : QState I) := TensorState ψ (Ket (0 : BitVec b))

/-- The fixed comparison may depend on an existing circuit control. -/
def testGate (f : I → BitVec b → Bool) :=
  PhaseOracle (fun p : I × BitVec b => f p.1 p.2)

/-- Fetch, compare and uncompute. This source construction uses two data
reads and exactly restores the workspace, with full interference on I. -/
theorem two_reads (T : I → BitVec b) (f : I → BitVec b → Bool) (ψ : QState I) :
    ApplyGate (fetch T) (ApplyGate (testGate f) (ApplyGate (fetch T) (clean b ψ))) =
      clean b (ApplyGate (PhaseOracle (fun i => f i (T i))) ψ) := by
  funext ⟨i,w⟩
  rw [fetched,testGate,applyGate_phaseOracle,fetched]
  by_cases hw : w = 0
  · subst w
    simp [clean,TensorState,Ket,applyGate_phaseOracle]
  · change w ≠ 0#b at hw
    simp [clean,TensorState,Ket,BitVec.xor_assoc,hw]

omit [DecidableEq I] in
/-- Lifting a fixed gate leaves the work register free for its next use. -/
theorem clean_gate (V : Matrix I I ℂ) (ψ : QState I) :
    ApplyGate (TensorGate V (1 : Matrix (BitVec b) (BitVec b) ℂ)) (clean b ψ) =
      clean b (ApplyGate V ψ) := by
  rw [clean,applyGate_tensorGate,applyGate_one,clean]

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
