/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Fifteen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A weight-two row with one enhanced neighbor

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace RowWitness

open EndBand

variable {q : ℝ}

/-- A two-bit word with a repeated neighbor. -/
def row : Bits 15 := turn 7 (turn 11 (origin 15))

/-- Its original Hamming weight is two. -/
theorem weight_row : weight row = 2 := by
  have e (i : Fin 15) : (row i).toNat =
      (if i = 7 then (1:ℕ) else 0) + if i = 11 then 1 else 0 := by
    by_cases h : i = 7
    · subst i
      simp [row,turn,origin]
    by_cases h' : i = 11 <;> simp [row,turn,origin,h,h']
  simp [weight,e,Finset.sum_add_distrib]

/-- The row is fixed by all fifteen transpositions. -/
theorem row_fixed : exchange row = row := by
  apply exchange_fixed
  · intro i hi
    have he : weight row = 1 := by rw [← hi,unitSite,turn_origin]
    rw [weight_row] at he
    contradiction
  intro i hi
  apply (tag i).property
  apply identify _ _ 7 11
  intro k h7 h11
  change target i k = false
  simp [hi,row,turn,h7,h11,origin]

/-- It has cost two also after the permutation. -/
theorem cost_row : cost witness row = 2 := by
  change (weight (exchange row):ℝ) = 2
  rw [row_fixed,weight_row,Nat.cast_ofNat]

/-- The removed coordinate is distinct from the test row. -/
theorem row_nonzero : row ≠ witness (origin 15) := by
  intro e
  have h := (cost_zero witness row).mpr e
  linarith [cost_row]

/-- None of its neighbors is the zero-cost word. -/
theorem neighbor_nonzero (i : Fin 15) : turn i row ≠ witness (origin 15) := by
  rw [fixed_zero]
  intro h
  have e := turn_eq.mp h
  have he := congrArg weight e
  rw [turn_origin,weight_row] at he
  contradiction

/-- The third copy of the last bit completes a repeated word. -/
theorem neighbor (h : Cut q) : lowSite witness q (turn 3 row) := by
  let b : {x : Bits 4 // x ≠ origin 4} := ⟨turn 3 (origin 4),turn_ne _ _⟩
  refine (low_iff h _).mpr ⟨tag.symm b,?_⟩
  rw [target,Equiv.apply_symm_apply]
  change copies (turn 3 (origin 4)) = turn 3 row
  exact funext (by decide : ∀ i, copies (turn 3 (origin 4)) i = turn 3 row i)

end RowWitness

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
