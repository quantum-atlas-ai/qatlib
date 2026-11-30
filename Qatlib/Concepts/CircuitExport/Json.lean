/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Programs
public import Qatlib.Concepts.CircuitExport.Modules
public import Qatlib.Concepts.CircuitExport.StaticPrograms
public import Qatlib.Concepts.CircuitExport.LchsGrid
public import Lean.Data.Json

public section

/-! Serialize open source circuits with exact rational angles and ordered interfaces. -/

namespace Qatlib.Concepts.CircuitExport

open Lean

/-- Serialize a reduced rational using its signed numerator and positive denominator. -/
private def rationalJson (value : Rat) : Json :=
  Json.mkObj [("num", Lean.toJson value.num), ("den", Lean.toJson value.den)]

/-- Serialize one named interface port. -/
private def portJson (port : Port) : Json :=
  Json.mkObj [("name", Lean.toJson port.name), ("width", Lean.toJson port.width)]

/-- Serialize the external name, signature, contract, and capabilities of a slot. -/
private def slotJson (slot : Slot) : Json :=
  let contract := match slot.contract with
    | .unitary => [("contract", Lean.toJson "unitary")]
    | .xorOracle => [("contract", Lean.toJson "xor")]
    | .phaseOracle => [("contract", Lean.toJson "phase")]
    | .blockEncoding scale => [("contract", Lean.toJson "block_encoding"), ("scale", rationalJson scale)]
  Json.mkObj ([("name", Lean.toJson slot.name), ("ports", Lean.toJson (slot.ports.map portJson)),
    ("controlled", Lean.toJson slot.controlled), ("adjoint", Lean.toJson slot.adjoint)] ++ contract)

/-- Tag one syntax node with its operation name. -/
private def node (op : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("op", Lean.toJson op) :: fields)

/-- Serialize a wire view in its declared order. -/
private def wiresField {n width : Nat} (view : View n width) : String × Json :=
  ("wires", Lean.toJson view.wires)

/-- Carry the exact angle as a rational number of radians. -/
private def angleField (angle : Rat) : String × Json := ("angle", rationalJson angle)

/-- Encode the source syntax while preserving sequence, control, adjoints, and loops. -/
def Circuit.encode {slots : List Slot} {n : Nat} (definitions : Nat) : Circuit slots n → Json
  | .id => node "id"
  | .seq first second => node "seq" [("first", first.encode definitions), ("second", second.encode definitions)]
  | .h view => node "h" [wiresField view]
  | .x view => node "x" [wiresField view]
  | .z view => node "z" [wiresField view]
  | .ry angle view => node "ry" [wiresField view, angleField angle]
  | .phase angle view => node "phase" [wiresField view, angleField angle]
  | .gphase angle => node "gphase" [angleField angle]
  | .call slot view =>
    if slot.val < definitions then
      node "invoke" [("module", Lean.toJson slots[slot].name), wiresField view]
    else node "call" [("slot", Lean.toJson (slot.val - definitions)), wiresField view]
  | .control view value body =>
    node "control" [wiresField view, ("value", Lean.toJson value.val), ("body", body.encode definitions)]
  | .adjoint body => node "adjoint" [("body", body.encode definitions)]
  | .repeat count body => node "repeat" [("count", Lean.toJson count), ("body", body.encode definitions)]

/-- Encode a circuit whose calls are all external, as used in the v1 format. -/
def Circuit.toJson {slots : List Slot} {n : Nat} (body : Circuit slots n) : Json :=
  body.encode 0

/-- A definition has its own wire layout. Only the public ports participate in a call. -/
private def Definition.fields {available : List Slot} (d : Definition available) (definitions : Nat) :
    List (String × Json) :=
  [("ports", Lean.toJson (d.signature.ports.map portJson)),
   ("locals", Lean.toJson (d.locals.map portJson)), ("circuit", d.body.encode definitions)]

/-- Encode each definition once, with callees preceding their callers. -/
private def Library.encode {external available : List Slot} :
    Library external available → Array Json
  | .empty => #[]
  | .define prior d =>
    let modules := prior.encode
    modules.push (Json.mkObj (("name", Lean.toJson d.signature.name) :: d.fields modules.size))

/-- Serialize a statically wired module graph with named calls and late-bound slots. -/
def ModuleProgram.toJson (program : ModuleProgram) : Json :=
  let readout := program.readout.toList.map fun port => ("readout", Lean.toJson port)
  let modules := program.library.encode
  Json.mkObj ([("version", Lean.toJson (2 : Nat)), ("entry", Lean.toJson program.entry.signature.name),
    ("modules", .arr modules), ("slots", Lean.toJson (program.external.map slotJson))] ++
    program.entry.fields modules.size ++ readout)

/-- Encode a generated instance with its public interface and binding requirements. -/
def Instance.toJson (program : Instance) : Json :=
  let readout := program.readout.toList.map fun port => ("readout", Lean.toJson port)
  Json.mkObj ([("version", Lean.toJson (1 : Nat)), ("entry", Lean.toJson program.entry),
    ("ports", Lean.toJson (program.ports.map portJson)),
    ("slots", Lean.toJson (program.slots.map slotJson)), ("circuit", program.circuit.toJson)] ++ readout)

/-- Parse a nonnegative command-line integer with a parameter-specific error. -/
private def parseNat (label value : String) : Except String Nat :=
  match value.toNat? with
  | some number => .ok number
  | none => .error s!"{label} must be a nonnegative integer"

/-- Parse a strictly positive register width. -/
private def parsePositive (label value : String) : Except String {width : Nat // 0 < width} := do
  let width ← parseNat label value
  if h : 0 < width then return ⟨width, h⟩ else throw s!"{label} must be positive"

/-- Instantiate and encode a family selected by the source export command. -/
def exportJson (args : List String) : Except String Json := do
  match args with
  | ["lchs-grid", timeNum, timeDen, cutoff, nodes, precisionNum, precisionDen] =>
    let t ← parseNat "Time numerator" timeNum
    let dt ← parsePositive "Time denominator" timeDen
    let k ← parsePositive "Cutoff" cutoff
    let n ← parsePositive "Grid size" nodes
    let e ← parsePositive "Precision numerator" precisionNum
    let de ← parsePositive "Precision denominator" precisionDen
    let time := (t : Rat) / dt.val
    let precision := (e.val : Rat) / de.val
    let kernel := gridProgram k.val n.val precision
    let bits := selectorWidth n.val precision
    return kernel.toJson
      |>.setObjVal! "time" (rationalJson time)
      |>.setObjVal! "cutoff" (Lean.toJson k.val)
      |>.setObjVal! "selector_bits" (Lean.toJson bits)
      |>.setObjVal! "boundaries" (Lean.toJson (gridBoundaries k.val n.val bits))
      |>.setObjVal! "precision" (rationalJson precision)
      |>.setObjVal! "normalization" (rationalJson (gridScale k.val n.val))
      |>.setObjVal! "nodes" (Lean.toJson ((List.finRange n.val).map fun j =>
        rationalJson (gridPoint k.val n.val j)))
  | ["qpe", width, precision] =>
    return (qpe (← parsePositive "Target width" width).val
      (← parsePositive "Phase width" precision).val).toJson
  | ["compose", left, right, repetitions] =>
    let n ← parsePositive "Left width" left
    let m ← parsePositive "Right width" right
    return (composition n.val m.val (← parseNat "Repeat count" repetitions) n.property m.property).toJson
  | ["component", name, width, direction] =>
    let kind ← match name with
      | "increment" => pure Component.increment
      | "one-hot" => pure Component.oneHot
      | "clean-xor" => pure Component.cleanXor
      | _ => throw "Expected increment, one-hot or clean-xor"
    let inverse ← match direction with
      | "forward" => pure false
      | "inverse" => pure true
      | _ => throw "Expected forward or inverse"
    let n ← parseNat "Width" width
    if h : kind.minimum ≤ n then return (componentProgram kind n h inverse).toJson
    else throw s!"{name} requires at least {kind.minimum} wires"
  | _ => pure ()
  let program ← match args with
    | ["deutsch-jozsa", width] =>
      pure (instantiate .deutschJozsa (← parsePositive "Address width" width))
    | ["grover", width, iterations] =>
      pure (instantiate .grover (← parsePositive "Address width" width, ← parseNat "Iterations" iterations))
    | ["simon", width, answerWidth] =>
      pure (instantiate .simon (← parsePositive "Address width" width, ← parsePositive "Answer width" answerWidth))
    | ["lchs", target, signal] =>
      pure (instantiate .lchs (← parsePositive "Target width" target, ← parseNat "Branch signal width" signal))
    | _ => throw "Expected deutsch-jozsa WIDTH, grover WIDTH ITERATIONS, simon WIDTH ANSWER_WIDTH, lchs TARGET_WIDTH SIGNAL_WIDTH, lchs-grid TIME_NUM TIME_DEN CUTOFF NODES EPS_NUM EPS_DEN, qpe TARGET_WIDTH PHASE_WIDTH, compose LEFT_WIDTH RIGHT_WIDTH REPETITIONS, or component NAME WIDTH DIRECTION"
  unless program.circuit.wellFormed do
    throw "Generated circuit overlaps a control guard or exceeds a slot capability"
  match args with
  | "lchs" :: _ =>
    pure (program.toJson
      |>.setObjVal! "time" (rationalJson lchsTime)
      |>.setObjVal! "normalization" (rationalJson lchsScale)
      |>.setObjVal! "nodes" (Lean.toJson (List.ofFn (fun i => rationalJson (lchsNodes i)))))
  | _ => pure program.toJson

end Qatlib.Concepts.CircuitExport
