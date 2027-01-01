/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.AdjacentRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the printed implication, independently of the gap theorem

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

open scoped Classical

/-- Trial on page fifteen, setting the deleted coordinate to zero first. -/
def printed (π : Equiv.Perm (Bits 15)) (q : ℝ) (x : Bits 15) :=
  if x = π (origin 15) then 0
  else if lowSite π q x then factor q (9/10)*15 else 1

/-- The test row is above the original cutoff. -/
theorem normal (h : Cut q) : printed witness q row = 1 := by
  have he : ¬lowSite witness q row := fun e => by linarith [e.2,cost_row,(width h).2]
  simp [printed,row_nonzero,he]

/-- The three-site codeword is an enhanced neighbor. -/
theorem enhanced (h : Cut q) : printed witness q (turn 3 row) = factor q (9/10)*15 := by
  simp [printed,neighbor_nonzero,neighbor h]

/-- Even one such neighbor makes a large contribution to the sum. -/
theorem total (h : Cut q) :
    (26:ℝ) ≤ ∑ i, printed witness q (turn i row) := by
  have hμ := factor_bound h (s := 9/10) le_rfl (by norm_num)
  have he (i : Fin 15) :
      1 + (if i = 3 then (11:ℝ) else 0) ≤ printed witness q (turn i row) := by
    by_cases hi : i = 3
    · subst i
      rw [enhanced h,ite_eq_left rfl]
      linarith
    rw [ite_eq_right hi,add_zero,printed,ite_eq_right (neighbor_nonzero i)]
    split <;> linarith
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  norm_num [Finset.sum_add_distrib] at t
  exact t

/-- The actual quotient relative to the diagonal baseline is at most one half. -/
theorem failed (h : Cut q) :
    (model witness (9/10) *ᵥ printed witness q) row / printed witness q row -
      (1-9/10)/2*15 ≤ 1/2 := by
  rw [model,field_action,normal h,cost_row]
  push_cast
  linarith [total h]

/-- The original two events hold together yet the row bound used after (14) fails.
This concerns a deterministic step, without asserting anything about the asymptotic gap. -/
theorem counterexample (h : Cut q) :
    ∃ (π : Equiv.Perm (Bits 15)) (x : Bits 15),
      (∀ y i, lowSite π q y → ¬ lowSite π q (turn i y)) ∧
      (∀ y i j, lowSite π q (turn i y) → lowSite π q (turn j y) → i = j) ∧
      x ≠ π (origin 15) ∧ 0 < printed π q x ∧
      (model π (9/10) *ᵥ printed π q) x / printed π q x <
        (1-9/10)/2*15 + margin q (9/10) := by
  exact ⟨witness,row,isolated h,sparse h,row_nonzero,by rw [normal h];norm_num,
    by linarith [failed h,(margin_bounds h le_rfl (by norm_num)).1]⟩

end RowWitness

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
