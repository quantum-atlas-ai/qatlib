/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A passed elimination bounds every padded real input

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

/-- The scalar needed by a successful scan can always be chosen.
When the permission to choose it is false the bound is unconditional. -/
theorem scan_sound {rows : ℕ → Term} {M : Block} (hf : Padded f) (hd : D ≠ 0)
    (h : scan rows n j D M q = true) :
    Pass q (fun z => M.bound f j z/D+pending rows f z j n) := by
  induction n generalizing D M q j with
  | zero =>
    intro y
    refine ⟨y,fun _ => rfl,?_⟩
    simpa [pending] using finish_value hd (by exact h : finish D M = true) f j y
  | succ n ih =>
    let V := (rows j).insert D M
    let G := fun z => pending rows f z (j+1) n
    suffices Pass q (fun z =>
        V.value (f j) (f (j+1)) (f (j+2)) (f (j+3)) (f (j+4)) z/D+G z) by
      apply this.mono
      intro z
      dsimp only [V,G]
      rw [pending_succ,insertion _ hd,add_assoc]
    rw [scan] at h
    by_cases h₀ : j < 2
    · have hv : f j = 0 := by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
        · exact hf.1
        exact hf.2
      have he : scan rows n (j+1) D V.rest q = true := by
        simpa only [ite_eq_left h₀] using h
      rw [hv]
      simp only [Frame.skip]
      exact ih hd he
    have he : V.allowed D q = true ∧
        scan rows n (j+1) V.pivot (V.next D) (V.remaining D q) = true := by
      simpa only [ite_eq_right h₀,Bool.and_eq_true] using h
    exact Frame.lift he.1 hd _ _ _ _ _ G (ih (Frame.pivot_ne he.1) he.2)

/-- From an empty state there is no initial cost. This statement works
also for input functions with arbitrary continuation after the last row. -/
theorem scan_total {rows : ℕ → Term} (hf : Padded f)
    (h : scan rows n 0 1 emptyBlock q = true) :
    ∃ z, 0 ≤ ∑ j ∈ range n, (rows j).bound f j z := by
  obtain ⟨z,_,hz⟩ := scan_sound hf (by decide) h 0
  exact ⟨z,by simpa [pending,Block.bound,empty_value] using hz⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
