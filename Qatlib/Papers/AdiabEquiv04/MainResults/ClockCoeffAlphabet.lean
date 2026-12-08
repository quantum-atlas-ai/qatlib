/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# Finite coefficient alphabet for the five-local clock construction

For [AharonovEtAl2007Adiabatic], Theorem 3.1, each local matrix can
be written entry by entry over a fixed gate alphabet. Each token
denotes a constant or a specified entry of a fixed gate matrix,
multiplied by negative one half and optionally conjugated.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Basis of an ordered two-qubit gate. -/
abbrev GateBits := Fin 2 × Fin 2

/-- A numerical coefficient symbol relative to a fixed gate table. -/
inductive ClockCoefficient (Gate : Type) where
  | zero
  | one
  | half
  | gate (g : Gate) (adjoint : Bool) (row col : GateBits)
  deriving DecidableEq, Fintype

/-- Interpret one coefficient token, without rounding the input gate entries.
In an adjoint token the indices already address the transposed source entry. -/
noncomputable def ClockCoefficient.denote {Gate : Type} (table : Gate → GateBits → GateBits → ℂ) :
    ClockCoefficient Gate → ℂ
  | .zero => 0
  | .one => 1
  | .half => 1 / 2
  | .gate g adjoint row col =>
    -(1 / 2 : ℂ) * (if adjoint then star (table g row col) else table g row col)

/-- The local record tells the matrix emitter its stencil and, for
a propagation term, the corresponding fixed-alphabet gate. -/
inductive ClockLocalRecord (Gate : Type) where
  | clockInit
  | input
  | clockPenalty
  | first (g : Gate)
  | interior (g : Gate)
  | last (g : Gate)
  deriving DecidableEq, Fintype

namespace ClockLocalRecord

/-- Propagation uses two data wires followed by two or three clock
wires. Penalties use only the one or two wires they test. -/
abbrev arity {Gate : Type} : ClockLocalRecord Gate → ℕ
  | .clockInit => 1
  | .input | .clockPenalty => 2
  | .first _ | .last _ => 4
  | .interior _ => 5

/-- A local ordered computational-basis configuration. -/
abbrev Basis {Gate : Type} (record : ClockLocalRecord Gate) := Fin record.arity → Fin 2

/-- A suitable neighboring clock pattern selects the active bit
as before or after the propagation gate. -/
def phase (neighbors : Bool) (current : Fin 2) : Option Bool :=
  if neighbors then some (current == 1) else none

/-- Convert the row and column's clock phases to the local
propagation coefficient. -/
def propCell {Gate : Type} (g : Gate) (rowClock colClock : Option Bool)
    (row col : GateBits) : ClockCoefficient Gate :=
  match rowClock, colClock with
  | some true, some false => .gate g false row col
  | some false, some true => .gate g true col row
  | some _, some _ => if row = col then .half else .zero
  | _, _ => .zero

/-- Compute an individual entry of a local term. Each computation
uses at most five local bits on each side. -/
def cell {Gate : Type} (record : ClockLocalRecord Gate) :
    record.Basis → record.Basis → ClockCoefficient Gate :=
  match record with
  | .clockInit => fun x y => if x = y ∧ x 0 = 1 then .one else .zero
  | .input => fun x y => if x = y ∧ x 0 = 1 ∧ x 1 = 0 then .one else .zero
  | .clockPenalty => fun x y => if x = y ∧ x 0 = 0 ∧ x 1 = 1 then .one else .zero
  | .first g => fun x y =>
    propCell g (phase (x 3 == 0) (x 2)) (phase (y 3 == 0) (y 2)) (x 0, x 1) (y 0, y 1)
  | .interior g => fun x y =>
    propCell g (phase (x 2 == 1 && x 4 == 0) (x 3)) (phase (y 2 == 1 && y 4 == 0) (y 3))
      (x 0, x 1) (y 0, y 1)
  | .last g => fun x y =>
    propCell g (phase (x 2 == 1) (x 3)) (phase (y 2 == 1) (y 3)) (x 0, x 1) (y 0, y 1)

/-- Number local basis configurations with the first wire in the
least significant position. -/
def basisIndex {Gate : Type} (record : ClockLocalRecord Gate) :
    record.Basis ≃ Fin (2 ^ record.arity) := finFunctionFinEquiv

/-- Number the matrix pairs by rows and then columns. -/
def cellIndex {Gate : Type} (record : ClockLocalRecord Gate) :
    record.Basis × record.Basis ≃ Fin ((2 ^ record.arity) * (2 ^ record.arity)) :=
  (Equiv.prodCongr record.basisIndex record.basisIndex).trans finProdFinEquiv

/-- Output every coefficient explicitly, in row-major order. -/
def entries {Gate : Type} (record : ClockLocalRecord Gate) : List (ClockCoefficient Gate) :=
  List.ofFn fun i =>
    let xy := record.cellIndex.symm i
    record.cell xy.1 xy.2

/-- Each record emits one cell for every ordered pair of its local
basis states. -/
theorem entries_length {Gate : Type} (record : ClockLocalRecord Gate) :
    record.entries.length = (2 ^ record.arity) ^ 2 := by
  simp only [entries, List.length_ofFn, pow_two]

/-- Reading a listed coefficient by its row-major index recovers
the computed entry for that row and column. -/
theorem entries_get {Gate : Type} (record : ClockLocalRecord Gate) (row col : record.Basis) :
    record.entries[(record.cellIndex (row, col)).val]'(by
      rw [entries_length, pow_two]
      exact (record.cellIndex (row, col)).isLt) = record.cell row col := by
  simp only [entries, List.getElem_ofFn]
  exact congrArg (fun xy => record.cell xy.1 xy.2) (record.cellIndex.symm_apply_apply (row, col))

/-- A term has at most five wires and thus at most 1024 entries. -/
theorem entries_le {Gate : Type} (record : ClockLocalRecord Gate) :
    record.entries.length ≤ 1024 := by
  rw [entries_length]
  cases record <;> simp [arity]

/-- The explicit coefficient stream across a list of local terms. -/
def emit {Gate : Type} (records : List (ClockLocalRecord Gate)) : List (ClockCoefficient Gate) :=
  records.flatMap entries

/-- The explicit output word uses at most 1024 symbols per record. -/
theorem emit_length_le {Gate : Type} (records : List (ClockLocalRecord Gate)) :
    (emit records).length ≤ 1024 * records.length := by
  induction records with
  | nil => simp [emit]
  | cons record tail ih =>
    change (record.entries ++ emit tail).length ≤ 1024 * (tail.length + 1)
    rw [List.length_append, Nat.mul_succ]
    exact (Nat.add_le_add (entries_le record) ih).trans_eq (Nat.add_comm _ _)

end ClockLocalRecord

end Qatlib.Papers.AdiabEquiv04.MainResults
