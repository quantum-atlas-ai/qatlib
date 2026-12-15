/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Syntax

@[expose] public section

/-!
# Open circuits for oracle algorithms

The generators fix widths and iteration counts while leaving mathematical inputs as open slot
declarations. Deutsch–Jozsa and Simon expose terminal readout of the address register. Grover
retains its iteration body, and the four-node LCHS circuit retains the inverse of its selector
preparation. The LCHS angles and scale are the exact decimal parameters of the finite quadrature
instance with time `1/8` and nodes `-1`, `-1/2`, `0`, `1/2`.
-/

namespace Qatlib.Concepts.CircuitExport

/-- The input and answer interfaces of the Boolean Deutsch–Jozsa oracle. -/
def djSlot (width : Nat) : Slot :=
  ⟨"dj_function", [⟨"address", width⟩, ⟨"data", 1⟩], .xorOracle, true, true⟩

/-- Deutsch–Jozsa from a zero address and zero answer, with one XOR query. -/
def deutschJozsa (width : Nat) : Circuit [djSlot width] (width + 1) :=
  let input := View.slice 0 width (by omega : 0 + width ≤ width + 1)
  let answer := View.single (Fin.last width)
  .ofList [.x answer, .h answer, .h input, .call 0 (View.full _), .h input]

/-- The marked-state phase oracle interface of Grover search. -/
def groverSlot (width : Nat) : Slot :=
  ⟨"grover_wide_mark", [⟨"target", width⟩], .phaseOracle, true, true⟩

/-- Flip the sign when `wire` is the first set bit of the basis address. -/
def firstOnePhase {slots : List Slot} {width : Nat} (wire : Fin width) : Circuit slots width :=
  if wire.val = 0 then .z (View.single wire)
  else .control (View.slice 0 wire.val (by have := wire.isLt; omega))
    ⟨0, Nat.two_pow_pos _⟩ (.z (View.single wire))

/-- The product of the first-set-bit phases fixes zero and negates every other basis index. -/
def zeroReflection (slots : List Slot) (width : Nat) : Circuit slots width :=
  .ofList ((List.finRange width).map firstOnePhase)

/-- Grover's initialization followed by a static number of search iterations. -/
def grover (width iterations : Nat) : Circuit [groverSlot width] width :=
  let hadamards : Circuit [groverSlot width] width := .h (View.full width)
  .seq hadamards (.repeat iterations (.ofList [
    .call 0 (View.full _), hadamards, zeroReflection _ width, hadamards]))

/-- The ordered address and answer interfaces of a Simon XOR oracle. -/
def simonSlot (width answerWidth : Nat) : Slot :=
  ⟨"simon_function", [⟨"address", width⟩, ⟨"data", answerWidth⟩], .xorOracle, true, true⟩

/-- One Simon sample from the all-zero state, with terminal address readout. -/
def simon (width answerWidth : Nat) : Circuit [simonSlot width answerWidth] (width + answerWidth) :=
  let input := View.slice 0 width (by omega : 0 + width ≤ width + answerWidth)
  .ofList [.h input, .call 0 (View.full _), .h input]

/-- The four quadrature nodes, in selector order. -/
def lchsNodes (index : Fin 4) : Rat := (#v[-1, -1 / 2, 0, 1 / 2] : Vector Rat 4).get index

/-- The evolution time of the four-node finite quadrature instance. -/
def lchsTime : Rat := 1 / 8

/-- The common normalization of the four branch block encodings. -/
def lchsBranchScale : Rat := 2

/-- The outer normalization associated with the decimal selector rotations. -/
def lchsScale : Rat := 9867606471697511 / 10000000000000000

/-- The three selector rotation angles in exact rational radians. -/
def lchsAngles (index : Fin 3) : Rat := (#v[1732794281366022 / 1000000000000000,
  18036645050529792 / 10000000000000000, 14594553124539327 / 10000000000000000] :
  Vector Rat 3).get index

/-- The ordered open Hamiltonian simulation branches, with common public interfaces. -/
def lchsSlots (target signal : Nat) : List Slot := (List.finRange 4).map fun index =>
  ⟨s!"lchs_node_{index.val}", [⟨"target", target⟩, ⟨"signal", signal⟩],
    .blockEncoding lchsBranchScale, true, true⟩

/-- The two-qubit selector preparation, embedded at the given low and high wires. -/
def lchsPrepare {slots : List Slot} {n : Nat} (low high : Fin n) : Circuit slots n :=
  let low := View.single low
  let high := View.single high
  .ofList [.ry (lchsAngles 0) high,
    .control high ⟨0, by decide⟩ (.ry (lchsAngles 1) low),
    .control high ⟨1, by decide⟩ (.ry (lchsAngles 2) low)]

/-- The selector occupies the first two signal wires, with its low bit first. -/
def lchsSelectorView (target signal : Nat) : View (target + (2 + signal)) 2 :=
  View.slice target 2 (by omega)

/-- The branch receives the target followed by its signal wires, skipping the selector. -/
def lchsBranchView (target signal : Nat) : View (target + (2 + signal)) (target + signal) :=
  ⟨fun i => ⟨if i.val < target then i.val else i.val + 2, by have := i.isLt; split <;> omega⟩,
    fun {i j} eq => by
      apply Fin.ext
      have same := congrArg Fin.val eq
      change (if i.val < target then i.val else i.val + 2) =
        (if j.val < target then j.val else j.val + 2) at same
      split at same <;> split at same <;> omega⟩

/-- The branch slot at a given selector index. -/
def lchsSlotIndex (target signal : Nat) (index : Fin 4) : Fin (lchsSlots target signal).length :=
  ⟨index.val, by simp [lchsSlots]⟩

/-- Forward the ordered target and branch signal wires to the indicated slot. -/
def lchsBranch (target signal : Nat) (index : Fin 4) :
    Circuit (lchsSlots target signal) (target + (2 + signal)) :=
  .call (lchsSlotIndex target signal index)
    (cast (by simp [lchsSlotIndex, lchsSlots, Slot.width]) (lchsBranchView target signal))

/-- Branch selection with the selector and branch signal in disjoint views. -/
def lchsSelect (target signal : Nat) :
    Circuit (lchsSlots target signal) (target + (2 + signal)) :=
  .ofList ((List.finRange 4).map fun index =>
    .control (lchsSelectorView target signal) index (lchsBranch target signal index))

/-- Prepare, select the branch coherently, then unprepare the selector. -/
def lchs (target signal : Nat) : Circuit (lchsSlots target signal) (target + (2 + signal)) :=
  let selector := lchsSelectorView target signal
  let prepare : Circuit (lchsSlots target signal) (target + (2 + signal)) :=
    lchsPrepare (selector 0) (selector 1)
  .ofList [prepare, lchsSelect target signal, .adjoint prepare]

/-- Algorithms exposed by the common source generator. -/
inductive Family where
  | deutschJozsa | grover | simon | lchs
  deriving DecidableEq, Repr

/-- The dimensions fixed at instantiation. Depth zero is a valid Grover iteration count. -/
def Family.Parameters : Family → Type
  | .deutschJozsa => {width : Nat // 0 < width}
  | .grover => {width : Nat // 0 < width} × Nat
  | .simon => {width : Nat // 0 < width} × {width : Nat // 0 < width}
  | .lchs => {width : Nat // 0 < width} × Nat

/-- A generated open source circuit with ordered entry registers and optional terminal readout. -/
structure Instance where
  /-- Entry module name used by exporters. -/
  entry : String
  /-- Ordered registers defining the entry width. -/
  ports : List Port
  /-- Late-bound external inputs. -/
  slots : List Slot
  /-- Circuit on the flattened entry interface. -/
  circuit : Circuit slots (ports.map Port.width).sum
  /-- Terminal readout port, when the algorithm specifies one. -/
  readout : Option String

/-- Instantiate any registered circuit family through the same executable entry point. -/
def instantiate : (family : Family) → family.Parameters → Instance
  | .deutschJozsa, width =>
    ⟨"deutsch_jozsa", [⟨"input", width.val⟩, ⟨"answer", 1⟩], [djSlot width.val],
      by simpa using deutschJozsa width.val, some "input"⟩
  | .grover, (width, iterations) =>
    ⟨"grover_wide", [⟨"target", width.val⟩], [groverSlot width.val],
      by simpa using grover width.val iterations, some "target"⟩
  | .simon, (width, answerWidth) =>
    ⟨"simon_sample", [⟨"input", width.val⟩, ⟨"output", answerWidth.val⟩],
      [simonSlot width.val answerWidth.val], by simpa using simon width.val answerWidth.val, some "input"⟩
  | .lchs, (target, signal) =>
    ⟨"lchs_finite", [⟨"target", target.val⟩, ⟨"signal", 2 + signal⟩], lchsSlots target.val signal,
      by simpa using lchs target.val signal, none⟩

end Qatlib.Concepts.CircuitExport
