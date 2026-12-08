/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockRules

@[expose] public section

/-!
# The sites changed by one geometrical-clock step

[AharonovEtAl2007Adiabatic], §§4.3 and 4.4.2, changes one phase
in a down step, and changes a horizontal neighbor pair in an up step.
The two stage endpoints identify with the adjoining stages.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The first up-stage shape equals the all-second-phase down-stage endpoint. -/
theorem up_zero_eq_down_full (n R r : ℕ) :
    upShape (n := n) (R := R) r 0 = downShape r n := by
  funext site
  simp only [upShape, downShape, Nat.sub_zero]
  split_ifs <;> first | rfl | omega

/-- At the end of the up stage every active site has moved to the next column. -/
theorem up_full_eq_next_down (n R r : ℕ) :
    upShape (n := n) (R := R) r n = downShape (r + 1) 0 := by
  funext site
  simp only [upShape, downShape, Nat.sub_self, Nat.not_lt_zero, ite_false]
  split_ifs <;> first | rfl | omega

/-- A down step changes exactly the addressed row of its round column. -/
theorem down_step_changes {n R : ℕ} (r k : ℕ) (site : Site n R) :
    downShape r k site ≠ downShape r (k + 1) site ↔ site.2.val = r ∧ site.1.val = k := by
  simp only [downShape]
  split_ifs <;> simp_all <;> omega

/-- An up step changes exactly the two sites of its row in the two round columns. -/
theorem up_step_changes {n R : ℕ} (r k : ℕ) (hk : k < n) (site : Site n R) :
    upShape r k site ≠ upShape r (k + 1) site ↔
      (site.2.val = r ∨ site.2.val = r + 1) ∧ site.1.val = n - (k + 1) := by
  simp only [upShape]
  split_ifs <;> simp_all <;> omega

/-- The two differing sites in an actual up step form a horizontal nearest-neighbor edge. -/
theorem up_step_nearest {n R : ℕ} (r : Fin R) (k : ℕ) (hk : k < n) :
    ∃ p q : Site n R, HorizontalNeighbor p q ∧
      ∀ site : Site n R, upShape r.val k site ≠ upShape r.val (k + 1) site ↔ site = p ∨ site = q := by
  let row : Fin n := ⟨n - (k + 1), by omega⟩
  let p : Site n R := (row, r.castSucc)
  let q : Site n R := (row, r.succ)
  refine ⟨p, q, ⟨rfl, rfl⟩, ?_⟩
  intro site
  rw [up_step_changes r.val k hk]
  constructor
  · rintro ⟨hcol | hcol, hrow⟩
    · exact Or.inl (Prod.ext (Fin.ext hrow) (Fin.ext hcol))
    · exact Or.inr (Prod.ext (Fin.ext hrow) (Fin.ext hcol))
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr rfl, rfl⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
