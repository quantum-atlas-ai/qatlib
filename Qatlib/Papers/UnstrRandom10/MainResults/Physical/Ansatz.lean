/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.BasinEvent
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A two-valued test function and its exact row sums

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Two amplitudes on the scrambled low-cost set and on its complement. -/
def test (M : Finset (Bits n)) (π : Equiv.Perm (Bits n)) (a b : ℝ) (x : Bits n) :=
  if π.symm x ∈ M then a else b

/-- The two values give a strictly positive trial whenever both are positive. -/
theorem test_pos (M : Finset (Bits n)) (π : Equiv.Perm (Bits n))
    (ha : 0 < a) (hb : 0 < b) (x : Bits n) : 0 < test M π a b x := by
  unfold test
  split <;> assumption

/-- Exact one-flip row sum for the two-amplitude ansatz. -/
theorem test_sum (M : Finset (Bits n)) (π : Equiv.Perm (Bits n)) (a b : ℝ) (x : Bits n) :
    (∑ i, test M π a b (turn i x)) = n*b+(a-b)*(closeBits M π x).card := by
  have H (i : Fin n) :
      test M π a b (turn i x) = b+(a-b)*(if π.symm (turn i x) ∈ M then 1 else 0) := by
    unfold test
    split <;> ring
  simp_rw [H]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

/-- Upper bound that does not require an ordering of the trial values. -/
theorem test_sum_le (M : Finset (Bits n)) (π : Equiv.Perm (Bits n)) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (x : Bits n) {q : ℝ} (h : ((closeBits M π x).card:ℝ) ≤ q) :
    (∑ i, test M π a b (turn i x)) ≤ n*b+a*q := by
  rw [test_sum]
  gcongr
  exact sub_le_self a hb

/-- Test the full physical matrix via the existing stoquastic variational theorem. -/
theorem pointwise (hs : s ≤ 1) (hu : ∀ x, 0 < u x)
    (he : ∀ x, E*u x ≤ (model π s *ᵥ u) x) : E ≤ energy π s := by
  have h := stoquastic_groundEnergy_ge_min_quotient (model π s) (field_sign _ hs)
    (energy π s) (energy_lowest _ _) u hu
  refine le_trans ?_ h
  apply Finset.le_inf'
  intro x _
  exact (le_div_iff₀ (hu x)).mpr (he x)

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
