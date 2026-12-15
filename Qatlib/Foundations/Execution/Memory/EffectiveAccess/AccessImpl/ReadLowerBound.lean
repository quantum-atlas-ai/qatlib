/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Nontrivial.Basic
public import Qatlib.Foundations.Execution.Memory.EffectiveAccess.AccessImpl.Lookup

@[expose] public section

/-!
# Reading an unknown finite table

A deterministic implementation that only obtains the raw table through addressed reads has
the same run on any two inputs that agree along its read trace. Every coordinate on which the
required output is sensitive at an input must occur on that input's trace. Exact recovery of
an unrestricted table therefore reads every address, even when the reads are adaptive.

These are input acquisition bounds for classical deterministic reads. A supplied initialized
data structure, promises that restrict the allowed tables, and coherent queries change the
model.
-/

namespace Qatlib.Foundations.EffectiveAccess.AccessImpl

/-- A terminating raw-table reader. At each read, the observed value selects the continuation.
Only the interpreter receives the raw table. -/
inductive ReadProgram (I A Y : Type*) where
  | done (output : Y)
  | read (address : I) (next : A → ReadProgram I A Y)

/-- Execute a reader, returning its output and the addresses read in order, with repeats. -/
def ReadProgram.run {I A Y : Type*} (input : I → A) : ReadProgram I A Y → Y × List I
  | .done result => (result, [])
  | .read i next =>
      let result := run input (next (input i))
      (result.1, i :: result.2)

/-- Agreement along the trace of one input forces the same output and read count on a second
input. At each node the second run sees the same answer and takes the same branch. -/
theorem run_eq_of_agree_on_read_trace {I A Y : Type*} (left right : I → A)
    (program : ReadProgram I A Y)
    (agree : ∀ i ∈ (program.run left).2, left i = right i) :
    program.run left = program.run right := by
  induction program with
  | done y => rfl
  | read i next ih =>
      have sameAnswer : left i = right i := agree i (by simp [ReadProgram.run])
      have sameTail := ih (left i) fun j hj => agree j (by simp [ReadProgram.run, hj])
      simp only [ReadProgram.run]
      rw [← sameAnswer, sameTail]

/-- If the tree must distinguish two tables that differ only at `i`, the first run reads `i`. -/
theorem mem_read_trace_of_sensitive {I A Y : Type*} (left right : I → A)
    (program : ReadProgram I A Y) (i : I) (agree : ∀ j, j ≠ i → left j = right j)
    (different : (program.run left).1 ≠ (program.run right).1) :
    i ∈ (program.run left).2 := by
  classical
  by_contra missed
  apply different
  exact congrArg Prod.fst (run_eq_of_agree_on_read_trace left right program fun j hj =>
    agree j fun h => missed (h ▸ hj))

/-- Exact recovery of every unrestricted table requires every address to appear in the trace
on each input, provided each entry has at least two possible values. -/
theorem mem_read_trace_of_exact_recovery {I A Y : Type*} [Nontrivial A]
    (program : ReadProgram I A Y) (decode : Y → I → A)
    (correct : ∀ input, decode (program.run input).1 = input)
    (input : I → A) (i : I) : i ∈ (program.run input).2 := by
  classical
  obtain ⟨other, different⟩ := exists_ne (input i)
  let changed : I → A := fun j => if j = i then other else input j
  apply mem_read_trace_of_sensitive input changed program i
  · intro j hj
    simp [changed, hj]
  · intro same
    have decoded : input = changed := by
      rw [← correct input, ← correct changed, same]
    exact different (by simpa [changed] using (congrFun decoded i).symm)

/-- Recovering an unrestricted finite table exactly costs at least one read per address on
every run. The bound applies to the actual read count, even for adaptive trees. -/
theorem card_le_reads_of_exact_recovery {I A Y : Type*} [Fintype I] [Nontrivial A]
    (program : ReadProgram I A Y) (decode : Y → I → A)
    (correct : ∀ input, decode (program.run input).1 = input)
    (input : I → A) : Fintype.card I ≤ (program.run input).2.length := by
  classical
  have covered : Finset.univ ⊆ (program.run input).2.toFinset := by
    intro i _
    exact List.mem_toFinset.mpr (mem_read_trace_of_exact_recovery program decode correct input i)
  exact (by simpa only [Finset.card_univ] using Finset.card_le_card covered :
    Fintype.card I ≤ (program.run input).2.toFinset.card).trans (List.toFinset_card_le _)

/-- A deterministic compiler from raw word reads must read every address if its output word
implements the exact controlled lookup for each possible table. An enabled lookup with
a zero target decodes the entry from the compiled word. -/
theorem card_le_reads_of_compiling_lookup {I : Type*} [Fintype I] [BEq I] {w : Nat}
    [Nontrivial (BitVec w)] (program : ReadProgram I (BitVec w) (List (LookupGate I w)))
    (correct : ∀ raw p, runLookup (program.run raw).1 p = controlledLookup raw p)
    (input : I → BitVec w) : Fintype.card I ≤ (program.run input).2.length := by
  refine card_le_reads_of_exact_recovery program lookupMask (fun raw => ?_) input
  funext i
  have target := congrArg (fun p : Bool × I × BitVec w => p.2.2) (correct raw (true, i, 0))
  simpa [run_lookup_eq_controlled_lookup] using target

end Qatlib.Foundations.EffectiveAccess.AccessImpl
