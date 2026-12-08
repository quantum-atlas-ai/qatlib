/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.WireCopyMachine

@[expose] public section

/-!
# Complete tape copy for a binary wire table

The raw wire table is reused by the search for each query. This stage
creates a copy of that table with a linear native transition count.
-/

set_option autoImplicit false

open Turing
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeBulk

/-- Gather the complete source tape in reverse, then reuse the final
field-copy control to restore it and emit its copy. -/
def program : Bool → TM2.Stmt (fun _ : Fin 3 => Bool) Bool NativeCmp.Memory
  | false =>
    pop 0 (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.1)
        (push 1 (fun s => s.2.1) <|
          load (fun _ => NativeCopy.save none) (goto (fun _ => false)))
        (goto (fun _ => true))
  | true => NativeCopy.program true

/-- The complete tape copy needs just one additional work stack. -/
abbrev machine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := NativeCmp.Memory
  initialState := NativeCopy.save none
  m := program

/-- The configuration uses the same displayed tape layout as the
marked field copier. -/
def cfg (label : Option Bool) (source scratch dest : List Bool) : machine.Cfg :=
  ⟨label, NativeCopy.save none, NativeCopy.contents source scratch dest⟩

/-- Exact transition count of the full table copy. -/
def At (steps : ℕ) (a b : machine.Cfg) : Prop :=
  (flip bind machine.step)^[steps] (some a) = some b

/-- Lift a single native transition. -/
theorem At.one {a b : machine.Cfg} (h : machine.step a = some b) : At 1 a b := h

/-- Concatenate two native executions. -/
theorem At.append {m n : ℕ} {a b c : machine.Cfg} (h : At m a b) (g : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, g]

/-- Replace any one of the three concrete stack lists. -/
private theorem update_contents (q : Fin 3) (s t d r : List Bool) :
    Function.update (NativeCopy.contents s t d) q r =
      NativeCopy.contents (if q = 0 then r else s) (if q = 1 then r else t) (if q = 2 then r else d) := by
  funext i
  fin_cases i <;> fin_cases q <;> rfl

attribute [local simp] cfg NativeCopy.contents NativeCopy.save FinTM2.step program NativeCopy.program
  Turing.TM2.step Turing.TM2.stepAux update_contents

local macro "bulk_step" : tactic => `(tactic| (apply At.one; simp; rfl))

/-- Read every source bit once, followed by one empty-pop transition. -/
private theorem gather (source scratch dest : List Bool) :
    At (source.length + 1) (cfg (some false) source scratch dest)
      (cfg (some true) [] (source.reverse ++ scratch) dest) := by
  induction source generalizing scratch with
  | nil => bulk_step
  | cons b source ih =>
    have h : At 1 (cfg (some false) (b :: source) scratch dest)
        (cfg (some false) source (b :: scratch) dest) := by
      bulk_step
    simpa only [List.length_cons, Nat.add_comm 1 (source.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (b :: scratch))

/-- Restore the scratch stack into the original and the copied tape. -/
private theorem restore (scratch source dest : List Bool) :
    At (scratch.length + 1) (cfg (some true) source scratch dest)
      (cfg none (scratch.reverse ++ source) [] (scratch.reverse ++ dest)) := by
  induction scratch generalizing source dest with
  | nil => bulk_step
  | cons b scratch ih =>
    have h : At 1 (cfg (some true) source (b :: scratch) dest)
        (cfg (some true) (b :: source) scratch (b :: dest)) := by
      bulk_step
    simpa only [List.length_cons, Nat.add_comm 1 (scratch.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (b :: source) (b :: dest))

/-- A full table copy preserves its source, prepends the same bits to
the destination, and uses exactly two transitions per bit plus two. -/
theorem copies (source dest : List Bool) :
    At (2 * source.length + 2)
      (cfg (some false) source [] dest)
      (cfg none source [] (source ++ dest)) := by
  have h := gather source [] dest
  rw [List.append_nil] at h
  have g := restore source.reverse [] dest
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at g
  convert h.append g using 1
  omega

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeBulk
