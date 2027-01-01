/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Compare
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A bounded multiplication table for the auxiliary prime

All trial factors can be checked by multiplication and comparison alone.
The first accepted index implements the natural-number specification
used by the integer comparison.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

/-- A bounded table test for primality using products of natural numbers. -/
def trial (q : ℕ) : Prop :=
  2 ≤ q ∧ ∀ (u : Fin q) (v : Fin (q+1)), u.val * v.val = q → u.val = 1

/-- The table includes a quotient witness for every proper divisor. -/
theorem trial_iff (q : ℕ) : trial q ↔ Nat.Prime q := by
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨hq,h⟩
    refine ⟨hq, ?_⟩
    rintro u hu ⟨v,hv⟩
    have hm := Nat.le_of_dvd (show 0 < q by omega) (show v ∣ q from ⟨u,hv.trans (mul_comm _ _)⟩)
    exact h ⟨u,hu⟩ ⟨v,Nat.lt_succ_of_le hm⟩ hv.symm
  rintro ⟨hq,h⟩
  exact ⟨hq,fun u v e => h _ u.isLt ⟨v.val,e.symm⟩⟩

/-- Every query uses the least accepted candidate in the stated interval.
This exhibits a finite search in place of a primality oracle. -/
theorem trial_search (n : ℕ) :
    trial (nextPrime n) ∧ n+1 < nextPrime n ∧ nextPrime n ≤ 2*(n+1) ∧
      ∀ q ≤ 2*(n+1), n+1 < q → trial q → nextPrime n ≤ q := by
  obtain ⟨hp,hl,hu⟩ := prime_bound n
  refine ⟨(trial_iff _).mpr hp,hl,hu,fun q hq h h' => ?_⟩
  exact Nat.find_min' (Nat.exists_prime_lt_and_le_two_mul (n+1) (Nat.succ_ne_zero _))
    ⟨(trial_iff _).mp h',h,hq⟩

/-- A padded enumeration of all candidates and both trial factors. -/
abbrev TrialTable (U : ℕ) := Fin (U+1) × Fin (U+1) × Fin (U+1)

/-- Every entry of every required trial is in the padded table. -/
def trialIndex {q U : ℕ} (h : q ≤ U) (u : Fin q) (v : Fin (q+1)) : TrialTable U :=
  (⟨q,by omega⟩,⟨u.val,by omega⟩,⟨v.val,by omega⟩)

/-- The padded table charges one product comparison for each entry. -/
theorem trial_count (U : ℕ) : Fintype.card (TrialTable U) = (U+1)^3 := by
  simp only [TrialTable,Fintype.card_prod,Fintype.card_fin]
  ring

/-- The largest trial product is at most the square of the upper endpoint. -/
theorem trial_product {U : ℕ} (i : TrialTable U) : i.2.1.val * i.2.2.val ≤ U^2 := by
  rw [sq]
  exact Nat.mul_le_mul (Nat.le_of_lt_succ i.2.1.isLt) (Nat.le_of_lt_succ i.2.2.isLt)

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
