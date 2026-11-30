/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.QtmMachines.ReversibleOps.HistorySimulation

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.QtmMachines.ReversibleOps

private def stayRule : Machine Unit (Fin 2) := fun q a => ⟨q, a, .stay⟩

example (c : Configuration Unit (Fin 2)) : step stayRule c = c := by
  cases c
  simp [step, stayRule, HeadMove.offset]

example (c : Configuration Unit (Fin 2)) :
    let e := stepEquiv stayRule (by
      unfold IncomingDirectionUnique
      intros
      rfl) (by intro _ _ h; exact h)
    e.symm (step stayRule c) = c :=
  Equiv.symm_apply_apply _ _

private def conflictingMoves : Machine Unit (Fin 2) :=
  fun q a => ⟨q, a, if a = 0 then .left else .stay⟩

example : ¬ Function.Injective (step conflictingMoves) := by
  intro h
  have hmove := incomingDirectionUnique_of_step_injective conflictingMoves h () 0 () 1 rfl
  simp [conflictingMoves] at hmove

private def overwriteRule : Machine Unit (Fin 2) := fun q _ => ⟨q, 0, .right⟩

example (c : HistoryConfiguration Unit (Fin 2) 3) :
    popHistory overwriteRule (pushHistory overwriteRule c) = some c :=
  popHistory_pushHistory overwriteRule c

example (c : HistoryConfiguration Unit (Fin 2) 3) (time : ℕ) :
    ∃ r, executeHistory overwriteRule (fun _ _ => true) (bennettProgram time) c = some r ∧
      r.final.work = c.work ∧ r.final.history = c.history ∧
      r.final.output = (fun i => !(c.output i)) ∧ r.ticks = 2 * time + 3 := by
  obtain ⟨r, hr, hfinal, ht⟩ :=
    executeHistory_bennett overwriteRule (fun _ _ => true) time c
  refine ⟨r, hr, ?_, ?_, ?_, ht⟩ <;> simp [hfinal]

example (c : HistoryConfiguration Unit (Fin 2) 3) (p q : List HistoryOperation)
    (readOutput : Configuration Unit (Fin 2) → Fin 3 → Bool)
    (a b : HistoryExecution Unit (Fin 2) 3)
    (ha : executeHistory overwriteRule readOutput p c = some a)
    (hb : executeHistory overwriteRule readOutput q a.final = some b) :
    executeHistory overwriteRule readOutput (p ++ q) c =
      some ⟨b.final, a.ticks + b.ticks, max a.peak b.peak⟩ := by
  rw [executeHistory_append, ha]
  simp [hb]
