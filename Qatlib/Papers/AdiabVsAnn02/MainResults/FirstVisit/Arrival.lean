/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Warm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The first proposal crossing the temperature threshold

Reaching the actual optimum on the last proposal of a finite list is a
downhill move. The last bath can thus be changed for the visit calculation,
even if that proposal cools directly to temperature zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Visiting a target that is already present is certain. -/
theorem present (l : List (Trial n)) {z : State n} (hz : goal z) :
    success l z.1 z.2 = 1 := by
  cases l <;> simp only [success,Prod.mk.eta,hit,ite_eq_left hz]

/-- No bath can reject a proposal into the optimum. Hence the chance
of hitting in one step is independent of the bath. -/
theorem arrival (i : Option (Fin n)) (b d : Bath) (z : State n) :
    success [⟨i,b⟩] z.1 z.2 = success [⟨i,d⟩] z.1 z.2 := by
  by_cases h : goal z
  · rw [present _ h,present _ h]
  simp only [success,Prod.mk.eta,hit,ite_eq_right h,step]
  by_cases hy : goal (proposal i z)
  · have he : energy (proposal i z) ≤ energy z :=
      ((goal_iff _).mp hy).le.trans (energy_range z).1
    rw [propose_down b _ he,propose_down d _ he]
  · simp only [propose,ite_eq_right hy,ite_eq_right h,mul_zero,add_zero]

/-- The equality propagates through all previous proposals, with
their original temperatures and acceptance decisions. -/
theorem last_bath (l : List (Trial n)) (i : Option (Fin n)) (b d : Bath) :
    hit (step energy proposal) goal (l ++ [⟨i,b⟩]) =
      hit (step energy proposal) goal (l ++ [⟨i,d⟩]) := by
  induction l with
  | nil =>
    funext z
    exact arrival i b d z
  | cons c l ih =>
    funext z
    simp only [List.cons_append,hit,ih]

/-- First-visit probabilities from the initial law can be computed
at a common final temperature. -/
theorem initial_last (l : List (Trial n)) (i : Option (Fin n)) (b d : Bath) :
    initial (l ++ [⟨i,b⟩]) = initial (l ++ [⟨i,d⟩]) := by
  simp only [initial_eq,success,last_bath l i b d]

/-- A prefix down to temperature one can be extended by a single
proposal of any temperature with the same bound in the new length. -/
theorem crossing (l : List (Trial n)) (hc : Cooling l)
    (hl : ∀ c ∈ l, Real.exp (-1) ≤ c.bath.rate) (d : Trial n) :
    initial (l ++ [d]) ≤ warmCost n (l.length+1) := by
  let b := Bath.finite 1 zero_le_one
  let e : Trial n := ⟨d.site,b⟩
  have he : e.bath.rate = Real.exp (-1) := rfl
  have hm : Cooling (l ++ [e]) := by
    refine List.pairwise_append.mpr ⟨hc,by simp,?_⟩
    intro c h f hf
    obtain rfl := List.mem_singleton.mp hf
    exact he.le.trans (hl c h)
  have hr (c) (h : c ∈ l ++ [e]) : Real.exp (-1) ≤ c.bath.rate := by
    rcases List.mem_append.mp h with h|h
    · exact hl c h
    · rw [List.mem_singleton.mp h,he]
  have hi : initial (l ++ [d]) = initial (l ++ [e]) := initial_last l d.site d.bath b
  rw [hi]
  simpa only [List.length_append,List.length_singleton,warmCost,budget,allowance] using until_one _ hm hr

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
