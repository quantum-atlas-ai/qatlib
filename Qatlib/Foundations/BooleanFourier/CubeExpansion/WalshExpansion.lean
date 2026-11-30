/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Walsh expansion on a finite sign cube

Boolean coordinates encode signs, with `true` representing +1. Each square-free monomial
is indexed by its actual set of variables. Coefficients use the uniform average, so Parseval
identifies the coefficient inner product with the normalized inner product on functions.
The centering criterion also applies to a finite family of predicates with arbitrary weights,
including a probability mass function with no assumptions about dependence of its coefficients.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.BooleanFourier.CubeExpansion

open scoped BigOperators
open Finset

/-- The cube with one sign coordinate for each element of `ι`. -/
abbrev SignCube (ι : Type*) := ι → Bool

/-- Interpret a Boolean coordinate as a real sign. -/
noncomputable def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- The product of the signs in the chosen subset of coordinates. -/
noncomputable def character {ι : Type*} (s : Finset ι) (x : SignCube ι) : ℝ :=
  ∏ i ∈ s, boolSign (x i)

/-- Uniform average of a real function on a finite type. -/
noncomputable def uniformMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

/-- Uniform mean of the squared deviations from the mean. -/
noncomputable def uniformVariance {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  uniformMean (fun x => (f x - uniformMean f) ^ 2)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fourier coefficient at a subset is its normalized correlation with the character. -/
noncomputable def coefficient (f : SignCube ι → ℝ) (s : Finset ι) : ℝ :=
  uniformMean (fun x => f x * character s x)

/-- Evaluate the square-free polynomial with the given coefficients on the sign cube. -/
noncomputable def evaluate (a : Finset ι → ℝ) (x : SignCube ι) : ℝ :=
  ∑ s, a s * character s x

/-- There are two choices per coordinate, including one assignment for the empty cube. -/
theorem card_signCube : Fintype.card (SignCube ι) = 2 ^ Fintype.card ι := by
  simp [SignCube, Fintype.card_pi]

/-- Two signs multiply to +1 exactly when the corresponding Booleans agree. -/
private theorem boolSign_mul (b c : Bool) :
    boolSign b * boolSign c = if b = c then 1 else -1 := by
  cases b <;> cases c <;> norm_num [boolSign]

/-- Write the character as a product over all coordinates, with omitted factors equal to one. -/
private theorem character_eq_prod (s : Finset ι) (x : SignCube ι) :
    character s x = ∏ i, if i ∈ s then boolSign (x i) else 1 :=
  (Fintype.prod_extend_by_one s (fun i => boolSign (x i))).symm

/-- The uniform inner product of two characters is their Kronecker delta. -/
theorem character_orthogonality (s t : Finset ι) :
    uniformMean (fun x : SignCube ι => character s x * character t x) =
      if s = t then 1 else 0 := by
  classical
  let factor (i : ι) (b : Bool) :=
    (if i ∈ s then boolSign b else 1) * (if i ∈ t then boolSign b else 1)
  have hsum : ∑ x : SignCube ι, character s x * character t x =
      ∏ i, ∑ b : Bool, factor i b := by
    rw [Fintype.prod_sum]
    simp only [character_eq_prod, ← Finset.prod_mul_distrib, factor]
  rw [uniformMean, hsum, card_signCube]
  by_cases h : s = t
  · subst t
    have hfactor (i : ι) : (∑ b : Bool, factor i b) = 2 := by
      by_cases hi : i ∈ s <;> norm_num [factor, hi, Fintype.sum_bool, boolSign]
    simp_rw [hfactor]
    simp [Nat.cast_pow]
  · have hex : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! hn
      exact h (Finset.ext hn)
    obtain ⟨i, hi⟩ := hex
    have hzero : (∑ b : Bool, factor i b) = 0 := by
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
        simp_all [factor, boolSign]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp [h]

/-- Summing over all subsets gives the point-mass kernel times the size of the cube. -/
theorem sum_character_mul (x y : SignCube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (Fintype.card (SignCube ι) : ℝ) else 0 := by
  classical
  rw [show (∑ s : Finset ι, character s x * character s y) =
      ∏ i, (boolSign (x i) * boolSign (y i) + 1) by
    simpa only [character, ← Finset.prod_mul_distrib, Finset.prod_const_one, mul_one]
      using (Fintype.prod_add (fun i => boolSign (x i) * boolSign (y i))
        (fun _ : ι => (1 : ℝ))).symm]
  by_cases h : x = y
  · subst y
    norm_num [boolSign_mul, card_signCube, Finset.prod_const, Nat.cast_pow]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by norm_num [boolSign_mul, hi])]
    simp [h]

/-- Uniform averaging commutes with finite linear combinations. -/
theorem uniformMean_sum_mul {α β : Type*} [Fintype α] [Fintype β]
    (w : β → ℝ) (f : β → α → ℝ) :
    uniformMean (fun x => ∑ j, w j * f j x) = ∑ j, w j * uniformMean (f j) := by
  simp only [uniformMean, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Fourier analysis recovers the coefficients of a square-free polynomial. -/
@[simp] theorem coefficient_evaluate (a : Finset ι → ℝ) (s : Finset ι) :
    coefficient (evaluate a) s = a s := by
  classical
  simp [coefficient, evaluate, Finset.sum_mul, mul_assoc, uniformMean_sum_mul,
    character_orthogonality, mul_ite, eq_comm]

/-- Every real function on the sign cube equals its multilinear Fourier expansion. -/
@[simp] theorem evaluate_coefficient (f : SignCube ι → ℝ) (x : SignCube ι) :
    evaluate (coefficient f) x = f x := by
  classical
  calc
    evaluate (coefficient f) x =
        (∑ s, ∑ y, f y * (character s y * character s x)) /
          (Fintype.card (SignCube ι) : ℝ) := by
      simp only [evaluate, coefficient, uniformMean, div_mul_eq_mul_div, Finset.sum_div,
        Finset.sum_mul, mul_assoc]
    _ = f x := by
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, sum_character_mul, mul_ite]

/-- The multilinear expansion exists and its entire coefficient family is unique. -/
theorem existsUnique_expansion (f : SignCube ι → ℝ) :
    ∃! a : Finset ι → ℝ, ∀ x, evaluate a x = f x := by
  refine ⟨coefficient f, evaluate_coefficient f, ?_⟩
  intro a ha
  funext s
  have he : evaluate a = f := funext ha
  rw [← he, coefficient_evaluate]

/-- The Fourier transform preserves the uniform real inner product. -/
theorem parseval_inner (f g : SignCube ι → ℝ) :
    uniformMean (fun x => f x * g x) = ∑ s, coefficient f s * coefficient g s := by
  simp only [coefficient]
  rw [← uniformMean_sum_mul]
  congr 1
  funext x
  rw [show f x = evaluate (coefficient f) x from (evaluate_coefficient f x).symm]
  simp only [evaluate, Finset.sum_mul, coefficient, mul_assoc, mul_comm (g x)]

/-- The uniform mean square equals the squared Euclidean norm of the coefficients. -/
theorem parseval (f : SignCube ι → ℝ) :
    uniformMean (fun x => f x ^ 2) = ∑ s, coefficient f s ^ 2 := by
  simpa only [pow_two] using parseval_inner f f

/-- The constant coefficient is the uniform mean. -/
@[simp] theorem coefficient_empty (f : SignCube ι → ℝ) :
    coefficient f ∅ = uniformMean f := by
  simp [coefficient, character]

/-- Subtracting the uniform mean removes exactly the empty-set coefficient. -/
theorem coefficient_centered (f : SignCube ι → ℝ) (s : Finset ι) :
    coefficient (fun x => f x - uniformMean f) s =
      if s = ∅ then 0 else coefficient f s := by
  have h : uniformMean (fun x => character s x) = if (∅ : Finset ι) = s then 1 else 0 := by
    simpa only [character, Finset.prod_empty, one_mul]
      using character_orthogonality (∅ : Finset ι) s
  simp only [coefficient, uniformMean] at h ⊢
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
  rw [h]
  by_cases hs : s = ∅
  · simp [hs, character]
  · simp [hs, Ne.symm hs]

/-- Variance equals the Fourier energy at nonempty subsets. -/
theorem variance_eq_sum_coefficients (f : SignCube ι → ℝ) :
    uniformVariance f = ∑ s ∈ (univ : Finset (Finset ι)).erase ∅, coefficient f s ^ 2 := by
  rw [uniformVariance, parseval]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset ι))]
  have hzero : coefficient (fun x => f x - uniformMean f) ∅ = 0 :=
    (coefficient_centered f ∅).trans (by simp)
  rw [hzero, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact Finset.sum_congr rfl fun s hs => by
    simp [coefficient_centered, (Finset.mem_erase.mp hs).1]

/-- The weighted sum of centered functions vanishes pointwise exactly when all weighted
nonempty coefficients vanish. Probability weights give the predicate typicality criterion. -/
theorem weighted_centered_eq_zero_iff {β : Type*} [Fintype β] (w : β → ℝ)
    (f : β → SignCube ι → ℝ) :
    (∀ x, ∑ j, w j * (f j x - uniformMean (f j)) = 0) ↔
      ∀ s : Finset ι, s ≠ ∅ → ∑ j, w j * coefficient (f j) s = 0 := by
  let g : SignCube ι → ℝ := fun x => ∑ j, w j * (f j x - uniformMean (f j))
  have hc (s : Finset ι) :
      coefficient g s = ∑ j, w j * (if s = ∅ then 0 else coefficient (f j) s) := by
    unfold g
    conv_lhs => unfold coefficient
    simp only [Finset.sum_mul, mul_assoc, uniformMean_sum_mul]
    change (∑ j, w j * coefficient (fun x => f j x - uniformMean (f j)) s) = _
    simp only [coefficient_centered]
  change (∀ x, g x = 0) ↔ _
  constructor
  · intro hg s hs
    have hz : coefficient g s = 0 := by simp [coefficient, uniformMean, hg]
    simpa [hc, hs] using hz
  · intro hw x
    rw [← evaluate_coefficient g x]
    have hz (s : Finset ι) : coefficient g s = 0 := by
      by_cases hs : s = ∅
      · simp [hc, hs]
      · simpa [hc, hs] using hw s hs
    simp [evaluate, hz]

end Qatlib.Foundations.BooleanFourier.CubeExpansion
