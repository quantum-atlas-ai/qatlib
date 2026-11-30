/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.OfFn
import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Reversible lookup from explicit rows

An addressed lookup XORs a fixed-width word into the answer register and preserves the address.
The construction compiles a list of explicit rows into a word of equality-guarded XOR
instructions. For distinct addresses it agrees with ordinary lookup using zero for a missing
row. The instructions act on basis labels, so their exact agreement as permutations also
specifies their action under coherent linear extension. An external control bit is preserved.

The charge is one equality-guarded word XOR per row, including zero-valued rows. Compiling
from a dense table enumerates every address. These counts are at the instruction level.
Finite gate set decomposition, memory fabrication and amplitude preparation require further
constructions.
-/

namespace Qatlib.Foundations.EffectiveAccess.AccessImpl

/-- A lookup operation preserves the control and address and XORs the addressed value into
the target when enabled. Its inverse is the same operation. -/
def controlledLookup {I : Type*} {w : Nat} (value : I → BitVec w) :
    Bool × I × BitVec w ≃ Bool × I × BitVec w where
  toFun p := (p.1, p.2.1, p.2.2 ^^^ if p.1 then value p.2.1 else 0)
  invFun p := (p.1, p.2.1, p.2.2 ^^^ if p.1 then value p.2.1 else 0)
  left_inv p := by simp [BitVec.xor_assoc]
  right_inv p := by simp [BitVec.xor_assoc]

/-- The disabled control acts as the identity, including on a nonzero target. -/
@[simp] theorem controlled_lookup_false {I : Type*} {w : Nat} (value : I → BitVec w)
    (i : I) (target : BitVec w) : controlledLookup value (false, i, target) = (false, i, target) := by
  simp [controlledLookup]

/-- The enabled control XORs the value into an arbitrary target. -/
@[simp] theorem controlled_lookup_true {I : Type*} {w : Nat} (value : I → BitVec w)
    (i : I) (target : BitVec w) :
    controlledLookup value (true, i, target) = (true, i, target ^^^ value i) := rfl

/-- Forward and inverse addressed lookup are the same basis permutation. -/
theorem controlled_lookup_symm {I : Type*} {w : Nat} (value : I → BitVec w) :
    (controlledLookup value).symm = controlledLookup value := by
  exact Equiv.ext fun _ => rfl

/-- A single word XOR guarded by equality with an address. -/
structure LookupGate (I : Type*) (w : Nat) where
  address : I
  mask : BitVec w

/-- The gate's XOR contribution at a given address. -/
def LookupGate.atAddress {I : Type*} {w : Nat} [BEq I] (gate : LookupGate I w) (i : I) :
    BitVec w :=
  if i == gate.address then gate.mask else 0

/-- Execute a sequence of guarded XOR instructions in program order. Each instruction uses the
original control and address, which all instructions preserve. -/
def runLookup {I : Type*} {w : Nat} [BEq I] (word : List (LookupGate I w))
    (p : Bool × I × BitVec w) : Bool × I × BitVec w :=
  word.foldl (fun state gate => controlledLookup gate.atAddress state) p

/-- The net XOR mask of an explicit word at one address. Repeated addresses contribute by XOR. -/
def lookupMask {I : Type*} {w : Nat} [BEq I] (word : List (LookupGate I w)) (i : I) :
    BitVec w :=
  word.foldr (fun gate mask => gate.atAddress i ^^^ mask) 0

/-- The instruction sequence agrees with a single lookup of the accumulated mask on every
control, address and target. -/
theorem run_lookup_eq_controlled_lookup {I : Type*} {w : Nat} [BEq I]
    (word : List (LookupGate I w)) (p : Bool × I × BitVec w) :
    runLookup word p = controlledLookup (lookupMask word) p := by
  obtain ⟨enabled, i, target⟩ := p
  induction word generalizing target with
  | nil =>
      cases enabled <;> simp [runLookup, lookupMask]
  | cons gate word ih =>
      cases enabled with
      | false =>
          simpa [runLookup] using ih target
      | true =>
          simpa [runLookup, lookupMask, BitVec.xor_assoc] using ih (target ^^^ gate.atAddress i)

/-- Running the same word twice restores all registers. -/
theorem run_lookup_involutive {I : Type*} {w : Nat} [BEq I] (word : List (LookupGate I w)) :
    Function.Involutive (runLookup word) := by
  intro p
  rw [run_lookup_eq_controlled_lookup, run_lookup_eq_controlled_lookup,
    ← controlled_lookup_symm (lookupMask word)]
  exact (controlledLookup (lookupMask word)).apply_symm_apply p

/-- Compile each supplied address and value into one guarded XOR instruction. -/
def compileLookup {I : Type*} {w : Nat} (rows : List (I × BitVec w)) : List (LookupGate I w) :=
  rows.map fun row => ⟨row.1, row.2⟩

/-- The compiled word has exactly one instruction for each input row. -/
@[simp] theorem compile_lookup_length {I : Type*} {w : Nat} (rows : List (I × BitVec w)) :
    (compileLookup rows).length = rows.length := by
  simp [compileLookup]

/-- With distinct addresses, the compiled mask is ordinary association-list lookup with
zero as the default value. -/
theorem lookup_mask_compile_eq {I : Type*} {w : Nat} [BEq I] [LawfulBEq I]
    (rows : List (I × BitVec w)) (distinct : (rows.map Prod.fst).Nodup) (i : I) :
    lookupMask (compileLookup rows) i = (rows.lookup i).getD 0 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      obtain ⟨address, value⟩ := row
      simp only [List.map_cons, List.nodup_cons] at distinct
      have step : lookupMask (compileLookup ((address, value) :: rows)) i =
          (if i == address then value else 0) ^^^ lookupMask (compileLookup rows) i := rfl
      rw [step, List.lookup_cons]
      by_cases hit : i = address
      · subst i
        have missing : rows.lookup address = none := by
          apply List.lookup_eq_none_iff.mpr
          intro p hp
          have ne : address ≠ p.1 := fun h => distinct.1
            (List.mem_map.mpr ⟨p, hp, h.symm⟩)
          simpa using ne
        simp [ih distinct.2, missing]
      · have miss : (i == address) = false := beq_eq_false_iff_ne.mpr hit
        simp [miss, ih distinct.2]

/-- An entry present in a distinct-address table is returned by ordinary lookup. -/
theorem lookup_of_mem_of_distinct {I V : Type*} [BEq I] [LawfulBEq I]
    (rows : List (I × V)) (distinct : (rows.map Prod.fst).Nodup)
    {i : I} {value : V} (mem : (i, value) ∈ rows) :
    rows.lookup i = some value := by
  induction rows with
  | nil => simp at mem
  | cons row rows ih =>
      obtain ⟨address, payload⟩ := row
      simp only [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp mem with same | inTail
      · cases same
        simp
      · have ne : i ≠ address := fun h => distinct.1
          (List.mem_map.mpr ⟨(i, value), inTail, h⟩)
        simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr ne] using ih distinct.2 inTail

/-- A distinct-address sparse table compiles to its controlled zero-default lookup. -/
theorem run_compile_lookup {I : Type*} {w : Nat} [BEq I] [LawfulBEq I]
    (rows : List (I × BitVec w)) (distinct : (rows.map Prod.fst).Nodup)
    (p : Bool × I × BitVec w) :
    runLookup (compileLookup rows) p =
      controlledLookup (fun i => (rows.lookup i).getD 0) p := by
  have masks : lookupMask (compileLookup rows) = fun i => (rows.lookup i).getD 0 :=
    funext (lookup_mask_compile_eq rows distinct)
  rw [run_lookup_eq_controlled_lookup, masks]

/-- Materialize each dense table entry once, in increasing address order. -/
def denseRows {n w : Nat} (value : Fin n → BitVec w) : List (Fin n × BitVec w) :=
  List.ofFn fun i => (i, value i)

/-- A dense table on `Fin n` compiles to exactly `n` word instructions, including rows with a
zero value. -/
theorem compile_dense_length {n w : Nat} (value : Fin n → BitVec w) :
    (compileLookup (denseRows value)).length = n := by
  simp [denseRows]

/-- Compiling an explicitly enumerated dense table realizes the original controlled lookup. -/
theorem run_compile_dense {n w : Nat} (value : Fin n → BitVec w)
    (p : Bool × Fin n × BitVec w) :
    runLookup (compileLookup (denseRows value)) p = controlledLookup value p := by
  have distinct : ((denseRows value).map Prod.fst).Nodup := by
    rw [denseRows, List.map_ofFn]
    exact List.nodup_ofFn_ofInjective fun _ _ h => h
  have readAt (i : Fin n) : (denseRows value).lookup i = some (value i) := by
    exact lookup_of_mem_of_distinct _ distinct (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simpa only [readAt, Option.getD_some] using run_compile_lookup (denseRows value) distinct p

end Qatlib.Foundations.EffectiveAccess.AccessImpl
