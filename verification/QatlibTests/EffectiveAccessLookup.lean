/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Foundations.EffectiveAccess.AccessImpl.ReadLowerBound
import Mathlib.Tactic.FinCases

set_option warningAsError true
set_option autoImplicit false

namespace QatlibTests.EffectiveAccessLookup

open Qatlib.Foundations.EffectiveAccess.AccessImpl

/-- Two stored three-bit words on a three-address space. -/
private def rows : List (Fin 3 × BitVec 3) := [(0, 5), (2, 3)]

/-- The same table, including its zero entry, represented as a dense function. -/
private def dense (i : Fin 3) : BitVec 3 :=
  if i = 0 then 5 else if i = 2 then 3 else 0

example (p : Bool × Fin 3 × BitVec 3) :
    runLookup (compileLookup rows) p = runLookup (compileLookup (denseRows dense)) p := by
  rw [run_compile_lookup rows (by decide), run_compile_dense]
  have values : (fun i => (rows.lookup i).getD 0) = dense := by
    funext i
    fin_cases i <;> rfl
  rw [values]

example : (compileLookup rows).length = 2 ∧ (compileLookup (denseRows dense)).length = 3 := by
  decide

example : runLookup (compileLookup rows) (true, 0, 6) = (true, 0, 3) := by decide

example : runLookup (compileLookup rows) (true, 2, 6) = (true, 2, 5) := by decide

example : runLookup (compileLookup rows) (true, 1, 6) = (true, 1, 6) := by decide

example : runLookup (compileLookup rows) (false, 0, 6) = (false, 0, 6) := by decide

example : (controlledLookup dense).symm (true, 0, 3) = (true, 0, 6) := by decide

/-- A repeated address makes this a valid XOR word but an invalid distinct-address table. -/
private def repeated : List (Fin 3 × BitVec 3) := [(0, 5), (0, 5)]

example : ¬ (repeated.map Prod.fst).Nodup := by decide

example : runLookup (compileLookup repeated) (true, 0, 6) ≠
    controlledLookup (fun i => (repeated.lookup i).getD 0) (true, 0, 6) := by decide

example (p : Bool × Fin 3 × BitVec 3) :
    runLookup (compileLookup repeated) (runLookup (compileLookup repeated) p) = p :=
  run_lookup_involutive (compileLookup repeated) p

/-- A detector that stops early after reading a marked first entry. -/
private def detector : ReadProgram (Fin 2) Bool Bool :=
  .read 0 fun first => if first then .done true else .read 1 fun last => .done last

example : (detector.run fun _ => true).2 = [0] := rfl

example : (detector.run fun _ => false).2 = [0, 1] := rfl

example : 1 ∈ (detector.run fun _ => false).2 := by
  apply mem_read_trace_of_sensitive (fun _ => false) (fun i => decide (i = 1)) detector 1
  · intro i hi
    simp [hi]
  · decide

example : let short : ReadProgram (Fin 2) Bool Bool := .read 0 ReadProgram.done
    (short.run fun _ => false).1 = (short.run fun i => decide (i = 1)).1 := rfl

/-- A two-read compiler that records both raw entries as guarded XOR instructions. -/
private def compiler : ReadProgram (Fin 2) (BitVec 2) (List (LookupGate (Fin 2) 2)) :=
  .read 0 fun first => .read 1 fun second => .done (compileLookup [(0, first), (1, second)])

/-- The compiler implements exact lookup on arbitrary raw words and arbitrary registers. -/
private theorem compiler_correct (raw : Fin 2 → BitVec 2) (p : Bool × Fin 2 × BitVec 2) :
    runLookup (compiler.run raw).1 p = controlledLookup raw p := by
  let rawRows : List (Fin 2 × BitVec 2) := [(0, raw 0), (1, raw 1)]
  change runLookup (compileLookup rawRows) p = controlledLookup raw p
  have distinct : (rawRows.map Prod.fst).Nodup := by
    change ([0, 1] : List (Fin 2)).Nodup
    decide
  rw [run_compile_lookup rawRows distinct]
  have values : (fun i => (rawRows.lookup i).getD 0) = raw := by
    funext i
    fin_cases i <;> rfl
  rw [values]

example (raw : Fin 2 → BitVec 2) : (compiler.run raw).2.length = Fintype.card (Fin 2) := by
  let _ : Nontrivial (BitVec 2) := ⟨0, 1, by decide⟩
  apply Nat.le_antisymm
  · simp [compiler, ReadProgram.run]
  · exact card_le_reads_of_compiling_lookup compiler compiler_correct raw

#print axioms controlled_lookup_symm
#print axioms run_lookup_eq_controlled_lookup
#print axioms run_lookup_involutive
#print axioms compile_lookup_length
#print axioms run_compile_lookup
#print axioms compile_dense_length
#print axioms run_compile_dense
#print axioms run_eq_of_agree_on_read_trace
#print axioms mem_read_trace_of_sensitive
#print axioms card_le_reads_of_exact_recovery
#print axioms card_le_reads_of_compiling_lookup
#print axioms compiler_correct

end QatlibTests.EffectiveAccessLookup
