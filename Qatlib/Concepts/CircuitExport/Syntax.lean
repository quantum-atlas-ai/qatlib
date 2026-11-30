/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Rat

@[expose] public section

/-!
# Executable open circuit syntax

An ordered view is an injection into the program wires. A call uses one such injection for all
its ports, so a well-typed call cannot alias wires between ports. Positions in a view, including
control pattern positions, are numbered from the least significant bit.
-/

namespace Qatlib.Concepts.CircuitExport

/-- An ordered, alias-free selection of `width` wires from `n` program wires. -/
structure View (n width : Nat) where
  /-- The physical wire at each position. -/
  wire : Fin width → Fin n
  /-- Two distinct positions cannot denote the same wire. -/
  injective : ∀ ⦃i j : Fin width⦄, wire i = wire j → i = j

instance {n width : Nat} : CoeFun (View n width) (fun _ => Fin width → Fin n) := ⟨View.wire⟩

/-- The wire numbers in a view, in port order. -/
def View.wires {n width : Nat} (view : View n width) : List Nat :=
  List.ofFn fun i => (view i).val

/-- The view of a contiguous interval beginning at `start`. -/
def View.slice {n : Nat} (start width : Nat) (within : start + width ≤ n) : View n width :=
  ⟨fun i => ⟨start + i, by have := i.isLt; omega⟩,
    fun {_ _} eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩

/-- The first `width` wires are indexed by the inclusion of finite indices. -/
@[simp] theorem View.slice_zero_apply {n width : Nat} (within : 0 + width ≤ n) (i : Fin width) :
    View.slice 0 width within i = Fin.castLE (by omega : width ≤ n) i :=
  Fin.ext (Nat.zero_add _)

/-- The view of every wire in order. -/
def View.full (n : Nat) : View n n := ⟨id, fun {_ _} eq => eq⟩

/-- The view of one wire. -/
def View.single {n : Nat} (wire : Fin n) : View n 1 :=
  ⟨fun _ => wire, fun {_ _} _ => Subsingleton.elim _ _⟩

/-- A single-wire view selects the same physical wire at its only position. -/
@[simp] theorem View.single_apply {n : Nat} (wire : Fin n) (i : Fin 1) :
    View.single wire i = wire := rfl

/-- An ordered port in the public interface of a circuit or slot. -/
structure Port where
  /-- Port name within the interface. -/
  name : String
  /-- Bit width of the port. -/
  width : Nat
  deriving DecidableEq, Repr

/-- The implemented action required of a late-bound slot. -/
inductive Contract where
  /-- An operation with a complete unitary action on its public wires. -/
  | unitary
  /-- Add the classical function value to the answer by bitwise XOR. -/
  | xorOracle
  /-- Multiply marked basis states by `-1` and preserve the rest. -/
  | phaseOracle
  /-- The zero-signal block encodes an operator divided by the declared scale. -/
  | blockEncoding (scale : Rat)
  deriving DecidableEq, Repr

/-- The name, ordered signature, and required capabilities of an external operation. -/
structure Slot where
  /-- Stable external binding name. -/
  name : String
  /-- Ordered public inputs. -/
  ports : List Port
  /-- Mathematical interpretation required from a binding. -/
  contract : Contract
  /-- Whether the operation may be used under coherent control. -/
  controlled : Bool
  /-- Whether the operation may be executed in reverse. -/
  adjoint : Bool
  deriving DecidableEq, Repr

/-- The total wire width of the public slot interface. -/
def Slot.width (slot : Slot) : Nat := (slot.ports.map Port.width).sum

/-- A structured circuit of width `n` with a fixed list of open slots. Angles are exact rationals
in radians. Sequence applies its first operand before its second. -/
inductive Circuit (slots : List Slot) (n : Nat) where
  | id
  | seq (first second : Circuit slots n)
  | h {width : Nat} (view : View n width)
  | x {width : Nat} (view : View n width)
  | z {width : Nat} (view : View n width)
  | ry (angle : Rat) (target : View n 1)
  | phase {width : Nat} (angle : Rat) (view : View n width)
  | gphase (angle : Rat)
  | call (slot : Fin slots.length) (view : View n slots[slot].width)
  | control {width : Nat} (view : View n width) (value : Fin (2 ^ width)) (body : Circuit slots n)
  | adjoint (body : Circuit slots n)
  | repeat (count : Nat) (body : Circuit slots n)

/-- Sequence a list of circuit fragments in execution order. -/
def Circuit.ofList {slots : List Slot} {n : Nat} : List (Circuit slots n) → Circuit slots n
  | [] => .id
  | body :: rest => .seq body (ofList rest)

/-- The wires mentioned in the circuit, including control guards. -/
def Circuit.wires {slots : List Slot} {n : Nat} : Circuit slots n → List Nat
  | .id | .gphase _ => []
  | .seq first second => first.wires ++ second.wires
  | .h view | .x view | .z view | .phase _ view => view.wires
  | .ry _ target => target.wires
  | .call _ view => view.wires
  | .control view _ body => view.wires ++ body.wires
  | .adjoint body | .repeat _ body => body.wires

/-- Check that the circuit protects control wires and uses only declared slot capabilities. -/
def Circuit.wellFormed {slots : List Slot} {n : Nat} (circuit : Circuit slots n)
    (underControl : Bool := false) (reversed : Bool := false) : Bool :=
  match circuit with
  | .seq first second => first.wellFormed underControl reversed &&
      second.wellFormed underControl reversed
  | .call slot _ => (!underControl || slots[slot].controlled) && (!reversed || slots[slot].adjoint)
  | .control view _ body => !view.wires.isEmpty && view.wires.all (fun wire => !body.wires.contains wire) &&
      body.wellFormed true reversed
  | .adjoint body => body.wellFormed underControl (!reversed)
  | .repeat _ body => body.wellFormed underControl reversed
  | _ => true

end Qatlib.Concepts.CircuitExport
