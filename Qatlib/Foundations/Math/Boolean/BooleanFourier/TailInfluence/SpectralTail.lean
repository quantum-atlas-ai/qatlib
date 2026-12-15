/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Boolean.BooleanFourier.CubeExpansion.DiscreteDerivative
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Influence and Fourier tail mass

Coordinate influence is the mean square of the half-difference derivative. Parseval identifies
it with the mass of coefficients containing that coordinate. Total influence is the first moment
of the spectrum's level, equivalently the sum of all strict tails. The tail estimate in this
module bounds Fourier mass, independently of pointwise large-deviation results.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.BooleanFourier.TailInfluence

open CubeExpansion Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mean square of the half-difference in coordinate `i`. -/
noncomputable def influence (f : SignCube ι → ℝ) (i : ι) : ℝ :=
  uniformMean (fun x => discreteDerivative f i x ^ 2)

/-- Sum of the coordinate influences. -/
noncomputable def totalInfluence (f : SignCube ι → ℝ) : ℝ := ∑ i, influence f i

/-- Fourier energy on sets of size strictly greater than `d`. -/
noncomputable def tailMass (f : SignCube ι → ℝ) (d : ℕ) : ℝ :=
  ∑ s : Finset ι, if d < s.card then coefficient f s ^ 2 else 0

/-- The derivative coefficients come from inserting the chosen coordinate into the index.
Indices that already contain it have zero coefficient. -/
theorem coefficient_discreteDerivative (f : SignCube ι → ℝ) (i : ι) (t : Finset ι) :
    coefficient (discreteDerivative f i) t =
      if i ∈ t then 0 else coefficient f (insert i t) := by
  have he (x : SignCube ι) : discreteDerivative f i x =
      ∑ s : Finset ι, (if i ∈ s then coefficient f s else 0) * character (s.erase i) x := by
    rw [discreteDerivative_eq_sum]
    simp only [ite_mul, zero_mul]
  simp only [coefficient, he, sum_mul, mul_assoc, uniformMean_sum_mul, character_orthogonality,
    mul_ite, mul_one, mul_zero]
  by_cases ht : i ∈ t
  · rw [ite_eq_left ht]
    apply sum_eq_zero
    intro s _
    have hne : s.erase i ≠ t := fun h => notMem_erase i s (h.symm ▸ ht)
    simp [hne]
  · rw [ite_eq_right ht, sum_eq_single (insert i t)]
    · simp [ht]
    · intro s _ hne
      by_cases hs : i ∈ s
      · have hne' : s.erase i ≠ t := fun h => hne (by rw [← h, insert_erase hs])
        simp [hne']
      · simp [hs]
    · simp

/-- Coordinate influence is exactly the spectral mass on indices containing the coordinate. -/
theorem influence_eq_sum (f : SignCube ι → ℝ) (i : ι) :
    influence f i = ∑ s : Finset ι, if i ∈ s then coefficient f s ^ 2 else 0 := by
  rw [influence, parseval]
  simp only [coefficient_discreteDerivative, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  have hcase (s : Finset ι) :
      (if i ∈ s then 0 else coefficient f (insert i s) ^ 2) =
        if i ∉ s then coefficient f (insert i s) ^ 2 else 0 := by
    by_cases hs : i ∈ s <;> simp [hs]
  simp_rw [hcase]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun t _ => insert i t) (fun t _ => by simp) ?_ ?_ (fun _ _ => rfl)
  · intro t ht u hu he
    have h := congrArg (fun s : Finset ι => s.erase i) he
    simpa [erase_insert, (mem_filter.mp ht).2, (mem_filter.mp hu).2] using h
  · intro s hs
    have hi := (mem_filter.mp hs).2
    exact ⟨s.erase i, by simp, insert_erase hi⟩

/-- Total influence is Fourier mass weighted by the sizes of the index sets. -/
theorem totalInfluence_eq_sum (f : SignCube ι → ℝ) :
    totalInfluence f = ∑ s : Finset ι, (s.card : ℝ) * coefficient f s ^ 2 := by
  simp only [totalInfluence, influence_eq_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter]
  simp [nsmul_eq_mul]

/-- The zeroth strict Fourier tail is the variance. -/
theorem tailMass_zero (f : SignCube ι → ℝ) : tailMass f 0 = uniformVariance f := by
  rw [tailMass, variance_eq_sum_coefficients, ← sum_filter]
  congr 1
  ext s
  simp [Finset.card_pos, Finset.nonempty_iff_ne_empty, and_comm]

/-- Summing each strict tail once gives the total influence. -/
theorem sum_tailMass (f : SignCube ι → ℝ) :
    (∑ d ∈ range (Fintype.card ι), tailMass f d) = totalInfluence f := by
  simp only [tailMass, totalInfluence_eq_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter]
  have he : (range (Fintype.card ι)).filter (· < s.card) = range s.card := by
    ext d
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hd => ⟨hd.trans_le (card_le_univ s), hd⟩⟩
  simp [he, nsmul_eq_mul]

/-- The strict Fourier tail is at most total influence divided by the first level in the tail. -/
theorem tailMass_le_totalInfluence_div (f : SignCube ι → ℝ) (d : ℕ) :
    tailMass f d ≤ totalInfluence f / (d + 1 : ℝ) := by
  have hd : 0 < (d + 1 : ℝ) := by positivity
  apply (le_div_iff₀ hd).mpr
  rw [tailMass, sum_mul, totalInfluence_eq_sum]
  apply sum_le_sum
  intro s _
  split
  next hs =>
    rw [mul_comm (coefficient f s ^ 2)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hs) (sq_nonneg _)
  next =>
    simpa only [zero_mul] using
      mul_nonneg (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card) (sq_nonneg (coefficient f s))

end Qatlib.Foundations.BooleanFourier.TailInfluence
