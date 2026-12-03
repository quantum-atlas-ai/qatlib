module

public import Qatlib.Concepts.FiniteProb.GaussianBounds.GaussianPrefixPreparation

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Strict consumer for exact four-cell interval arithmetic
-/

public section

namespace QatlibTests.GaussianPrefixPreparationRegression

open Qatlib.Concepts.FiniteProb.GaussianBounds
open scoped BigOperators

/-- The polynomial primitive evaluated at four cell boundaries gives two
distinct normalized label weights. The assumed one-sided bin-mass estimates
then bound the squared error of the product amplitudes. -/
theorem four_cell_gaussian_prefix_product_error
    (mass : Fin 4 → ℝ) (K : ℕ)
    (hMass : ∀ j, 0 ≤ mass j) (hRoot : 0 < ∑ j, mass j)
    (hLower : ∀ j, mass j ≤ if j = 0 ∨ j = 3 then (1453 / 3840 : ℝ) else 1843 / 3840)
    (hUpper : ∀ j, (if j = 0 ∨ j = 3 then (1453 / 3840 : ℝ) else 1843 / 3840) ≤
      (1 + 1 / 24) * mass j) :
    (∑ f : Fin K → Fin 4,
      ((∏ i, Real.sqrt (mass (f i) / ∑ j, mass j)) -
        ∏ i, Real.sqrt (if f i = 0 ∨ f i = 3 then (1453 / 6592 : ℝ) else 1843 / 6592)) ^ 2) ≤
      (K : ℝ) * (1 / 24) ^ 2 := by
  let primitive (x : ℝ) := x - x ^ 3 / 6 + x ^ 5 / 40
  let endpoint (j : ℕ) : ℝ := -1 + (j : ℝ) / 2
  let estimate (j : Fin 4) := primitive (endpoint (j.val + 1)) - primitive (endpoint j.val)
  have hFour (j : Fin 4) :
      estimate j = if j = 0 ∨ j = 3 then (1453 / 3840 : ℝ) else 1843 / 3840 := by
    fin_cases j <;> norm_num [estimate, endpoint, primitive]
  have hTotal : (∑ j, estimate j) = 6592 / 3840 := by
    rw [Fin.sum_univ_four, hFour 0, hFour 1, hFour 2, hFour 3]
    norm_num
  have hNormalized (j : Fin 4) :
      estimate j / (∑ i, estimate i) =
        if j = 0 ∨ j = 3 then (1453 / 6592 : ℝ) else 1843 / 6592 := by
    rw [hFour j, hTotal]
    by_cases hj : j = 0 ∨ j = 3 <;> norm_num [hj]
  have hLow (j : Fin 4) : mass j ≤ estimate j := by rw [hFour]; exact hLower j
  have hUp (j : Fin 4) : estimate j ≤ (1 + 1 / 24) * mass j := by rw [hFour]; exact hUpper j
  have h := normalized_bin_product_amplitude_error_le mass estimate (1 / 24) K (by norm_num)
    hMass hRoot hLow hUp
  simpa only [hNormalized] using h

end QatlibTests.GaussianPrefixPreparationRegression
