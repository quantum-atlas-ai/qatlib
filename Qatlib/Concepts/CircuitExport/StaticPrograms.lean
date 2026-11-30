/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Modules

@[expose] public section

/-! Shared source circuits for phase estimation, reversible permutations and clean ancillas. -/

namespace Qatlib.Concepts.CircuitExport

/-- Full unitary interface for a defined or late-bound operation. -/
def unitarySlot (name : String) (ports : List Port) : Slot :=
  ⟨name, ports, .unitary, true, true⟩

/-- A positive single-bit coherent control. -/
def whenSet {available : List Slot} {width : Nat} (bit : Fin width)
    (body : Circuit available width) : Circuit available width :=
  .control (View.single bit) 1 body

/-- Controlled bit flip on the given ordered wires. -/
def cx {available : List Slot} {width : Nat} (source target : Fin width) : Circuit available width :=
  whenSet source (.x (View.single target))

/-- Reversible exchange used by register permutations. -/
def exchange {available : List Slot} {width : Nat} (left right : Fin width) : Circuit available width :=
  .ofList [cx left right, cx right left, cx left right]

/-- Truncate a positive Fourier angle to micro-radians, yielding a finite RIR decimal. -/
def fourierAngle (distance : Nat) : Rat :=
  ((3141592 / 2 ^ distance : Nat) : Rat) / 1000000

/-- Fourier gates retain their phase exponent until numeric lowering. -/
inductive FourierGate (n : Nat) where
  | h (wire : Fin n)
  | cp (first second : Fin n) (distance : Nat)
  | swap (first second : Fin n)

/-- A Fourier row in the public Qatlib basis, whose first wire is most significant. -/
def fourierRow (n a : Nat) (ha : a < n) : List (FourierGate n) :=
  .h ⟨a, ha⟩ :: (List.range' (a+1) (n-1-a)).pmap
    (fun c hc => FourierGate.cp ⟨a,ha⟩ ⟨c,hc⟩ (c-a))
    (fun c hc => by obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hc; omega)

/-- All rows up to the indicated upper bound, in phase-estimation order. -/
def fourierRows (n : Nat) : Nat → List (FourierGate n)
  | 0 => []
  | r+1 => if h : r < n then fourierRows n r ++ fourierRow n r h else []

/-- Trailing register reversal, represented by wire swaps. -/
def fourierSwaps (n : Nat) : Nat → List (FourierGate n)
  | 0 => []
  | m+1 => if h : m+1 ≤ n / 2 then
      fourierSwaps n m ++ [.swap ⟨m, by omega⟩ ⟨n-1-m, by omega⟩] else []

/-- Full positive-sign transform prior to finite decimal lowering. -/
def fourierWord (n : Nat) : List (FourierGate n) := fourierRows n n ++ fourierSwaps n (n / 2)

/-- Emit the physical primitive word for one local Fourier operation. -/
def FourierGate.emit {available : List Slot} {n : Nat} : FourierGate n → Circuit available n
  | .h wire => .h (View.single wire)
  | .cp a c distance => whenSet c (.phase (fourierAngle distance) (View.single a))
  | .swap a c => if a = c then .id else exchange a c

/-- The circuit uses the public Qatlib basis convention. Its caller orders its view accordingly. -/
def fourierCircuit (available : List Slot) (width : Nat) : Circuit available width :=
  .ofList ((fourierWord width).map FourierGate.emit)

/-- Signature of the reusable inverse Fourier transform on its phase register. -/
def inverseFourierSlot (width : Nat) : Slot := unitarySlot "inverse_qft" [⟨"phase", width⟩]

/-- The independently bound unitary of phase estimation. -/
def qpeSlot (width : Nat) : Slot := unitarySlot "qpe_unitary" [⟨"target", width⟩]

/-- The public QPE circuit preserves the target and reads out the little-endian phase port. -/
def qpe (width precision : Nat) : ModuleProgram :=
  let u := qpeSlot width
  let iqft : Definition [u] := ⟨inverseFourierSlot precision, [],
    by simpa [Slot.width, inverseFourierSlot, unitarySlot] using
      (Circuit.adjoint (fourierCircuit [u] precision))⟩
  let slots := [iqft.signature, u]
  let target := View.slice 0 width (by omega : 0 + width ≤ width + precision)
  let phase := View.slice width precision (by omega : width + precision ≤ width + precision)
  let applyU : Circuit slots (width + precision) := .call 1 (by
    simpa [slots, u, qpeSlot, unitarySlot, Slot.width] using target)
  let msbFirst : View (width + precision) precision :=
    ⟨fun i => phase i.rev, fun {_ _} eq => by simpa using congrArg Fin.rev (phase.injective eq)⟩
  let applyIQFT : Circuit slots (width + precision) := .call 0 (by
    simpa [slots, iqft, inverseFourierSlot, unitarySlot, Slot.width] using msbFirst)
  let powers := (List.finRange precision).map fun i => whenSet (phase i) (.repeat (2 ^ i.val) applyU)
  let body : Circuit slots (width + precision) := .ofList ([.h phase] ++ powers ++ [applyIQFT])
  let entry := unitarySlot "qpe" [⟨"target", width⟩, ⟨"phase", precision⟩]
  ⟨[u], slots, .define .empty iqft,
    ⟨entry, [], by simpa [entry, unitarySlot, Slot.width] using body⟩, some "phase"⟩

/-- An ordered pair spanning the last wire of the second port and the first wire of the first. -/
def crossingView (n m : Nat) (hn : 0 < n) (hm : 0 < m) : View (n + m + 1) 2 :=
  ⟨fun i => if i.val = 0 then ⟨n + m - 1, by omega⟩ else ⟨0, by omega⟩,
    by
      intro i j same
      have hi := i.isLt
      have hj := j.isLt
      apply Fin.ext
      have eq := congrArg Fin.val same
      split at eq <;> split at eq <;> simp_all <;> omega⟩

/-- Flip the low output conditioned on the other port, with a phase visible to enclosing controls. -/
def phasedCx : Definition [] :=
  ⟨unitarySlot "phased_cx" [⟨"control", 1⟩, ⟨"target", 1⟩], [],
    (.seq (cx 0 1) (.gphase (3 / 8)) : Circuit [] 2)⟩

/-- A composition example with two independent port widths, shared calls and a compact loop. -/
def composition (n m count : Nat) (hn : 0 < n) (hm : 0 < m) : ModuleProgram :=
  let wires := crossingView n m hn hm
  let reversed : View (n + m + 1) 2 :=
    ⟨fun i => wires i.rev, fun {_ _} eq => by
      simpa using congrArg Fin.rev (wires.injective eq)⟩
  let first : Circuit [phasedCx.signature] (n + m + 1) := .call 0 wires
  let second : Circuit [phasedCx.signature] (n + m + 1) := .call 0 reversed
  let body := first.seq (whenSet (Fin.last (n + m)) (.adjoint (.repeat count second)))
  let entry := unitarySlot "compose_views" [⟨"left", n⟩, ⟨"right", m⟩, ⟨"guard", 1⟩]
  ⟨[], [phasedCx.signature], .define .empty phasedCx,
    ⟨entry, [], by simpa [entry, unitarySlot, Slot.width, Nat.add_assoc] using body⟩, none⟩

/-- Flip one bit when every less significant input bit carries. -/
def carryStep {available : List Slot} {width : Nat} (i : Fin width) : Circuit available width :=
  let flip : Circuit available width := .x (View.single i)
  if i.val = 0 then flip else
    .control (View.slice 0 i.val (by have := i.isLt; omega))
      ⟨2 ^ i.val - 1, by have := Nat.two_pow_pos i.val; omega⟩ flip

/-- Descending order preserves the original carry bits until their last use. -/
def incrementLow (available : List Slot) (width : Nat) :
    (count : Nat) → count ≤ width → Circuit available width
  | 0, _ => .id
  | k + 1, bound => .seq (carryStep ⟨k, bound⟩) (incrementLow available width k (by omega))

/-- Addition of one modulo the register capacity. -/
def incrementCircuit (available : List Slot) (width : Nat) : Circuit available width :=
  incrementLow available width width (Nat.le_refl _)

/-- Left-to-right star transpositions move each category to the next wire. -/
def rotatePrefix (available : List Slot) (width : Nat) :
    (last : Nat) → last < width → Circuit available width
  | 0, _ => .id
  | k + 1, h => .seq (rotatePrefix available width k (by omega))
      (exchange ⟨0, by omega⟩ ⟨k+1,h⟩)

/-- Rotate a one-hot register, moving category j to (j+1) modulo its dimension. -/
def rotateCategories (available : List Slot) : (dimension : Nat) → Circuit available dimension
  | 0 => .id
  | k + 1 => rotatePrefix available (k+1) k (by omega)

/-- Compute the low bit into a local wire, use it on the high bit, then uncompute. -/
def cleanXorCircuit (available : List Slot) (width : Nat) (wide : 2 ≤ width) :
    Circuit available (width + 1) :=
  let low : Fin (width + 1) := ⟨0, by omega⟩
  let high : Fin (width + 1) := ⟨width - 1, by omega⟩
  let work := Fin.last width
  .ofList [cx low work, cx work high, cx low work]

/-- A reusable component and the scratch storage needed by its implementation. -/
inductive Component where
  | increment | oneHot | cleanXor
  deriving DecidableEq, Repr

/-- Public identifier of the implemented operation. -/
def Component.name : Component → String
  | .increment => "increment"
  | .oneHot => "one_hot_cycle"
  | .cleanXor => "clean_xor"

/-- Minimum valid dimension of the public interface. -/
def Component.minimum : Component → Nat
  | .cleanXor => 2
  | _ => 1

/-- Reference module, followed in its caller by a late-bound observation operation. -/
def componentProgram (kind : Component) (width : Nat) (hw : kind.minimum ≤ width)
    (inverse : Bool) : ModuleProgram :=
  let ports : List Port := [⟨"target", width⟩]
  let observe := unitarySlot "after_component" ports
  let sig := unitarySlot kind.name ports
  let component : Definition [observe] := match kind with
    | .increment => ⟨sig, [], by
      simpa [sig, ports, unitarySlot, Slot.width] using (incrementCircuit [observe] width)⟩
    | .oneHot => ⟨sig, [], by
      simpa [sig, ports, unitarySlot, Slot.width] using (rotateCategories [observe] width)⟩
    | .cleanXor => ⟨sig, [⟨"work", 1⟩], by
      simpa [sig, ports, unitarySlot, Slot.width] using (cleanXorCircuit [observe] width hw)⟩
  have signature : component.signature = sig := by cases kind <;> rfl
  let slots := [component.signature, observe]
  let call : Circuit slots width := .call 0 (by
    simpa [slots, signature, sig, unitarySlot, ports, Slot.width] using View.full width)
  let after : Circuit slots width := .call 1 (by
    simpa [slots, observe, unitarySlot, ports, Slot.width] using View.full width)
  let entry := unitarySlot "component_caller" ports
  ⟨[observe], slots, .define .empty component, ⟨entry, [], by
    simpa [entry, ports, unitarySlot, Slot.width] using
      ((if inverse then call.adjoint else call).seq after)⟩, some "target"⟩

end Qatlib.Concepts.CircuitExport
