/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Exact decoding of the sixteen rows of the five-qubit code

The wire order is `a,b,Q,c,d`. The three Hadamards of [LaflammeMiquelPazZurek1996],
Fig. 1, are evaluated with their `1/√2` factors omitted. Hence encoding followed by
decoding has scale eight. The source's `BS` represents `XZ = -iY`. The table records
both the decoded logical action and its difference from the printed overall sign.
-/

@[expose] public section

namespace Qatlib.Papers.PerfectQEC96.Construction

/-- Vectors with integer coefficients and the common normalisation omitted. -/
abbrev IntState := Fin 32 → ℤ

/-- A unit coordinate vector in the source wire order. -/
def inputKet (i : Fin 32) : IntState := fun j => if j = i then 1 else 0

/-- Convert the wire index to a low-end bit offset. -/
def wireBit (i : Fin 32) (w : Fin 5) : Bool := i.val.testBit (4 - w.val)

/-- Flip the bit at the given physical wire. -/
def flipWire (i : Fin 32) (w : Fin 5) : Fin 32 :=
  Fin.ofNat 32 (i.val ^^^ (2 ^ (4 - w.val)))

/-- The numerator of the Hadamard gate. -/
def intHadamard (w : Fin 5) (v : IntState) : IntState :=
  fun i => (if wireBit i w then -v i else v i) + v (flipWire i w)

/-- The controlled-NOT permutation in the source wire order. -/
def intCnot (c t : Fin 5) (v : IntState) : IntState :=
  fun i => v (if wireBit i c then flipWire i t else i)

/-- A conditional phase of pi, including open controls. -/
def intPhase (controls : List (Fin 5 × Bool)) (v : IntState) : IntState :=
  fun i => if controls.all (fun (w, b) => wireBit i w == b) then -v i else v i

/-- The ordered gates of Fig. 1a, with the common scale omitted. -/
def encoderGates : List (IntState → IntState) :=
  [intHadamard 0, intHadamard 1, intHadamard 3,
    intPhase [(1, true), (2, true), (3, true)],
    intPhase [(1, false), (2, true), (3, false)],
    intCnot 2 4, intCnot 0 2, intCnot 0 4, intCnot 3 2, intCnot 1 4,
    intPhase [(3, true), (4, true)]]

/-- The two codewords printed in Eq. (6), with their common scalar omitted. -/
def printedCodeword (q : Bool) (i : Fin 32) : ℤ :=
  if q then
    if ([31, 12, 25, 22] : List (Fin 32)).contains i then 1
    else if ([3, 16, 5, 10] : List (Fin 32)).contains i then -1 else 0
  else
    if ([0, 28, 26, 6, 9, 21] : List (Fin 32)).contains i then 1
    else if ([19, 15] : List (Fin 32)).contains i then -1 else 0

/-- The signed single-wire error `X^flip Z^phase`, acting on integer amplitudes. -/
def intError (w : Fin 5) (flip phase : Bool) (v : IntState) : IntState :=
  fun i =>
    let j := if flip then flipWire i w else i
    if phase && wireBit j w then -v j else v j

/-- One source error row and its decoded syndrome, logical action and two sign conventions. -/
structure SyndromeRow where
  /-- Position of the physical error. -/
  wire : Fin 5
  /-- Physical bit-flip component. -/
  bitFlip : Bool
  /-- Physical phase-flip component. -/
  phaseFlip : Bool
  /-- The four readout bits packed in the order `a,b,c,d`. -/
  syndrome : Fin 16
  /-- Logical bit-flip component after decoding. -/
  logicalFlip : Bool
  /-- Logical phase-flip component after decoding. -/
  logicalPhase : Bool
  /-- Whether the Fig. 1 gate calculation has negative overall sign. -/
  negative : Bool
  /-- Whether Table 1 prints a negative overall sign. -/
  printedNegative : Bool
  deriving DecidableEq

/-- The sixteen rows in source Table 1 order. -/
def sourceTable : Fin 16 → SyndromeRow :=
  ![⟨0, false, false, 0, false, false, false, false⟩,
    ⟨2, true, true, 13, true, true, true, true⟩,
    ⟨4, true, true, 15, false, true, false, true⟩,
    ⟨1, true, false, 1, false, true, false, false⟩,
    ⟨2, false, true, 10, false, true, false, false⟩,
    ⟨4, false, true, 12, false, true, false, false⟩,
    ⟨1, true, true, 5, false, true, true, false⟩,
    ⟨4, true, false, 3, false, false, false, true⟩,
    ⟨0, false, true, 8, false, false, false, true⟩,
    ⟨1, false, true, 4, false, false, false, true⟩,
    ⟨3, false, true, 2, false, false, false, true⟩,
    ⟨0, true, false, 6, true, false, true, true⟩,
    ⟨2, true, false, 7, true, false, true, true⟩,
    ⟨3, true, false, 11, true, false, true, true⟩,
    ⟨0, true, true, 14, true, false, false, true⟩,
    ⟨3, true, true, 9, true, false, false, true⟩]

/-- Insert the logical bit between the upper and lower readout bits. -/
def withLogical (s : Fin 16) (q : Bool) : Fin 32 :=
  Fin.ofNat 32 (8 * (s.val / 4) + 4 * q.toNat + s.val % 4)

/-- The gates of Fig. 1a produce both codewords printed in Eq. (6). -/
theorem source_encoder_codewords :
    ∀ q : Bool, ∀ i : Fin 32,
      encoderGates.foldl (fun v g => g v) (inputKet (withLogical 0 q)) i =
        printedCodeword q i := by
  decide +kernel

/-- Run encoding, the row error and inverse decoding, retaining the common scale eight. -/
def decodedBasis (r : SyndromeRow) (q : Bool) : IntState :=
  let v := encoderGates.foldl (fun v g => g v) (inputKet (withLogical 0 q))
  let v := intError r.wire r.bitFlip r.phaseFlip v
  encoderGates.reverse.foldl (fun v g => g v) v

/-- The integer numerator of the decoded logical action predicted by a syndrome row. -/
def tableBasis (r : SyndromeRow) (q : Bool) : IntState :=
  fun i => (if r.negative != (r.logicalPhase && q) then -8 else 8) *
    inputKet (withLogical r.syndrome (r.logicalFlip != q)) i

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Every source row decodes to its exact syndrome and signed logical action on both basis inputs. -/
theorem source_syndrome_table (r : Fin 16) :
    ∀ q : Bool, ∀ i : Fin 32, decodedBasis (sourceTable r) q i = tableBasis (sourceTable r) q i := by
  fin_cases r <;> decide +kernel

/-- The sixteen error rows have distinct readout words. -/
theorem source_syndromes_distinct :
    Function.Injective (fun i => (sourceTable i).syndrome) := by
  decide +kernel

/-- The row list contains each single-wire nonidentity Pauli. -/
theorem source_errors_complete (w : Fin 5) (b s : Bool) (h : b || s) :
    ∃ i : Fin 16, (sourceTable i).wire = w ∧ (sourceTable i).bitFlip = b ∧
      (sourceTable i).phaseFlip = s := by
  fin_cases w <;> cases b <;> cases s <;> first | contradiction | decide +kernel

/-- The recovered integer state keeps the original logical input and the common branch sign. -/
theorem source_recovery_table (r : Fin 16) (q : Bool) (i : Fin 32) :
    let row := sourceTable r
    let v := intError 2 row.logicalFlip false (decodedBasis row q)
    intError 2 false row.logicalPhase v i =
      (if row.negative then -8 else 8) * inputKet (withLogical row.syndrome q) i := by
  revert q i
  fin_cases r <;> decide +kernel

/-- The printed sign differs from the gate calculation on exactly these eight syndromes. -/
theorem source_printed_phase_difference (r : Fin 16) :
    ((sourceTable r).negative != (sourceTable r).printedNegative) =
      ([15, 5, 3, 8, 4, 2, 14, 9] : List (Fin 16)).contains (sourceTable r).syndrome := by
  fin_cases r <;> decide +kernel

end Qatlib.Papers.PerfectQEC96.Construction
