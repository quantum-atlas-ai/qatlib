/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Compiler
public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Experiment
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Implement the precise controlled marker used in the counting sampler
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

open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- Searching the table T for a specified value. -/
def hits (T : I → BitVec b) (v : BitVec b) :=
  Finset.univ.filter (fun i => T i = v)

omit [DecidableEq I] in
/-- The target condition used after a value lookup. -/
theorem member (T : I → BitVec b) (v : BitVec b) (i : I) :
    i ∈ hits T v ↔ T i = v := by simp [hits]

/-- The reflection used by amplitude estimation is the predicate phase. -/
theorem mark (S : Finset I) : preparedMark S = SetOracle S := by
  ext i j
  simp only [preparedMark,SetOracle,PhaseOracle,
    Qatlib.Foundations.InstrumentCore.Measurement.Projector, Matrix.sub_apply,
    Matrix.smul_apply,Matrix.diagonal_apply,Matrix.one_apply,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S <;> norm_num [hi]
  · simp [hij]

/-- A counting query retains the old clock and control wires. Its only
data address is the third coordinate. -/
abbrev Registers (P : ℕ) (I : Type) := Fin P × Bool × I

/-- The fixed gate compares the value *and* the existing control. -/
def compareValue (v : BitVec b) (p : Registers P I) (w : BitVec b) :=
  p.2.1 && decide (w = v)

/-- The data table is accessed at the existing address and is independent
of the spectator clock and control. -/
def rows (P : ℕ) (T : I → BitVec b) (p : Registers P I) := T p.2.2

/-- The actual controlled marking matrix in terms of its selector predicate. -/
theorem controlled_phase (P : ℕ) (S : Finset I) :
    PhaseOracle (fun p : Registers P I => p.2.1 && decide (p.2.2 ∈ S)) =
      aeControlledGate P (preparedMark S) := by
  rw [mark]
  ext ⟨j,e,x⟩ ⟨l,d,y⟩
  simp only [aeControlledGate,TensorGate,Matrix.kroneckerMap_apply,controlOracle,
    select,SetOracle,PhaseOracle,Matrix.diagonal_apply,Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hj : j = l
  · subst l
    by_cases hx : x = y
    · subst y
      by_cases he : x ∈ S <;> cases e <;> cases d <;> simp [he]
    · cases e <;> cases d <;> simp [hx]
  · simp [hj]

/-- This is the same controlled marker as in the actual counting circuit,
including the off-control branch. -/
theorem controlled (P : ℕ) (T : I → BitVec b) (v : BitVec b) :
    PhaseOracle (fun p => compareValue v p (rows P T p)) =
      aeControlledGate P (preparedMark (hits T v)) := by
  rw [← controlled_phase]
  congr 1
  funext p
  by_cases hv : T p.2.2 = v <;> simp [compareValue,rows,member,hv]

/-- The table permutation makes one ordinary value read and acts as the
identity on both spectator coordinates. -/
theorem address (T : I → BitVec b) (ψ : QState (Registers P I × BitVec b))
    (j : Fin P) (e : Bool) (i : I) (w : BitVec b) :
    ApplyGate (fetch (rows P T)) ψ ((j,e,i),w) = ψ ((j,e,i),w ^^^ T i) :=
  fetched _ _ _ _

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
