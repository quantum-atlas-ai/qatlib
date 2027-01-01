/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Downhill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Steepest descent follows a shortest path, as asserted in Figure 1

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

/-- The only site with zero remaining steps is the minimum. -/
theorem height_zero (x : Tree k) : height x = 0 ↔ x = apex := by
  constructor
  · intro h
    induction x using sites with
    | center => rfl
    | inner | ends | spine | leaves => rw [height] at h; omega
  · rintro rfl
    rfl

/-- Each edge changes the height by at most one. -/
theorem one_step {x y : Tree k} (h : (graph k).Adj x y) : height x ≤ height y+1 := by
  rcases le_total (cost y) (cost x) with hl|hl
  · rw [(downhill h hl).1,height_step]
    omega
  · rw [(downhill h.symm hl).1,height_step]
    omega

/-- Any walk requires at least the difference in remaining heights. -/
theorem any_walk {x y : Tree k} (p : (graph k).Walk x y) :
    height x ≤ p.length+height y := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have he := one_step h
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- The descent walk uses the unique cheaper neighbor at every step. -/
theorem follows (x : Tree k) :
    ∃ p : (graph k).Walk x apex, p.length = height x ∧
      ∀ d ∈ p.darts, d.snd = parent d.fst ∧ cost d.snd < cost d.fst := by
  by_cases h : x = apex
  · subst x
    exact ⟨.nil,rfl,by simp⟩
  have hn := mt (height_zero x).mp h
  have hd : height (parent x) < height x := by rw [height_step]; omega
  obtain ⟨p,hp,hu⟩ := follows (parent x)
  refine ⟨.cons (step x h).1 p,?_,?_⟩
  · rw [SimpleGraph.Walk.length_cons,hp,height_step]
    omega
  · intro d h'
    rw [SimpleGraph.Walk.darts_cons,List.mem_cons] at h'
    rcases h' with rfl|h'
    · exact ⟨rfl,(step x h).2⟩
    exact hu d h'
termination_by height x

/-- A path of least length from every initial vertex, using at most ℓ downhill steps. -/
theorem shortest (x : Tree k) :
    ∃ p : (graph k).Walk x apex, p.length ≤ k+2 ∧
      (∀ d ∈ p.darts, d.snd = parent d.fst ∧ cost d.snd < cost d.fst) ∧
      ∀ q : (graph k).Walk x apex, p.length ≤ q.length := by
  obtain ⟨p,hp,hd⟩ := follows x
  refine ⟨p,?_,hd,fun q => ?_⟩
  · rw [hp]
    induction x using sites <;> rw [height] <;> omega
  · rw [hp]
    simpa [height] using any_walk q

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
