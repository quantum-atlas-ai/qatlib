/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCongruenceBudget

@[expose] public section

/-!
# Widths before the counted modular elimination

[Kitaev1995], Section 4. The denominator fold has a polynomial
bit bound even before testing the common modulus against the
source register size. Clearing denominators and evaluating
each character also use polynomial-width integer operands.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Every partial common denominator of a table with individual
denominators at most two to the input bit bound has polynomial
bit length in the number of entries, even for invalid samples. -/
theorem asp_row_modulus_subset_bound {k m : ℕ} (b : Fin m → Fin k → ℚ) (n : ℕ)
    (h : ∀ i j, (b i j).den ≤ 2^n) (s : Finset (Fin m × Fin k)) :
    s.lcm (fun p => (b p.1 p.2).den) ≤ 2^(n*s.card) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.lcm_insert, Finset.card_insert_of_notMem hp, Nat.mul_add, Nat.mul_one, pow_add]
    have hs : 0 < s.lcm (fun p => (b p.1 p.2).den) :=
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun c _ => (b c.1 c.2).den_ne_zero))
    apply (Nat.lcm_le_mul (b p.1 p.2).den_pos hs).trans
    rw [Nat.mul_comm (2^(n*s.card))]
    exact Nat.mul_le_mul (h p.1 p.2) ih

/-- The full denominator-clearing modulus has polynomial bit length
in the register dimensions, including on inconsistent samples. -/
theorem asp_row_modulus_table_bits {k m : ℕ} (b : Fin m → Fin k → ℚ) (n : ℕ)
    (h : ∀ i j, (b i j).den ≤ 2^n) : (aspRowModulus b).size ≤ n*(m*k)+1 := by
  have hs := asp_row_modulus_subset_bound b n h Finset.univ
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hs
  apply Nat.size_le.mpr
  exact hs.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

/-- Given cap-sized numerators and an accepted modulus, every
integer coefficient from denominator clearing fits the square of the cap. -/
theorem asp_modular_row_magnitude {k m : ℕ} (b : Fin m → Fin k → ℚ) (n : ℕ)
    (hD : aspRowModulus b ≤ 2^n) (h : ∀ i j, (b i j).num.natAbs ≤ 2^n)
    (i : Fin m) (j : Fin k) : (aspModularRow b i j).natAbs ≤ 2^(2*n) := by
  rw [aspModularRow, Int.natAbs_mul, Int.natAbs_natCast, two_mul n, pow_add]
  exact Nat.mul_le_mul (h i j) ((Nat.div_le_self _ _).trans hD)

/-- Every partial dot product in a new character lift has polynomial
bit length when both input vectors have the supplied magnitude bounds. -/
theorem asp_modular_form_subset_bits {k : ℕ} (v r : AspLattice k) (u w : ℕ)
    (hv : ∀ j, (v j).natAbs ≤ 2^u) (hr : ∀ j, (r j).natAbs ≤ 2^w) (s : Finset (Fin k)) :
    (∑ j ∈ s, v j * r j).natAbs.size ≤ u+w+k+1 := by
  have hsum : (∑ j ∈ s, v j*r j).natAbs ≤ 2^(u+w+k) := by
    calc
      _ ≤ ∑ j ∈ s, (v j*r j).natAbs := Int.natAbs_sum_le s _
      _ ≤ ∑ _ ∈ s, 2^(u+w) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Int.natAbs_mul, pow_add]
        exact Nat.mul_le_mul (hv j) (hr j)
      _ = s.card*2^(u+w) := by simp
      _ ≤ 2^k*2^(u+w) := Nat.mul_le_mul_right _ (s.card_le_univ.trans (by
        simpa using (Nat.lt_two_pow_self (n := k)).le))
      _ = _ := by rw [Nat.mul_comm, ← pow_add]
  apply Nat.size_le.mpr
  exact hsum.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
