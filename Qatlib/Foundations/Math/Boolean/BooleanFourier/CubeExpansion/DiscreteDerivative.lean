/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Boolean.BooleanFourier.CubeExpansion.WalshExpansion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discrete derivatives on the sign cube

The derivative is the half-difference across a coordinate and has the same value at both
endpoints of each edge. Differentiating an expansion keeps precisely the monomials containing
that coordinate and deletes it from their variable sets. Two separated derivative values give
a uniform variance bound. A predicate with values in `{0, 1}` has derivative values separated
by at least one half whenever they differ, so the bound needs a nonconstant derivative.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.BooleanFourier.CubeExpansion

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Half the difference of the values with the selected sign fixed to +1 and −1. -/
noncomputable def discreteDerivative (f : SignCube ι → ℝ) (i : ι) (x : SignCube ι) : ℝ :=
  (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- The derivative is insensitive to the original value of the differentiated coordinate. -/
@[simp] theorem discreteDerivative_update (f : SignCube ι → ℝ) (i : ι) (x : SignCube ι)
    (b : Bool) : discreteDerivative f i (Function.update x i b) = discreteDerivative f i x := by
  simp [discreteDerivative, Function.update_idem]

/-- A monomial differentiates to zero if it omits the coordinate, and otherwise loses its factor. -/
theorem discreteDerivative_character (s : Finset ι) (i : ι) (x : SignCube ι) :
    discreteDerivative (character s) i x =
      if i ∈ s then character (s.erase i) x else 0 := by
  have hprod (t : Finset ι) (ht : i ∉ t) (b : Bool) :
      character t (Function.update x i b) = character t x := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => ht (h ▸ hj)
    rw [Function.update_of_ne hji]
  by_cases hi : i ∈ s
  · have hchar (b : Bool) : character s (Function.update x i b) =
        character (s.erase i) x * boolSign b := by
      rw [← hprod _ (Finset.notMem_erase i s) b]
      simp only [character, ← Finset.prod_erase_mul s _ hi, Function.update_self]
    simp [discreteDerivative, hi, hchar, boolSign]
  · simp [discreteDerivative, hi, hprod s hi]

/-- The derivative is the sum over Fourier monomials containing the chosen coordinate, with their
original coefficients and the chosen factor removed. -/
theorem discreteDerivative_eq_sum [Fintype ι] (f : SignCube ι → ℝ) (i : ι) (x : SignCube ι) :
    discreteDerivative f i x =
      ∑ s : Finset ι, if i ∈ s then coefficient f s * character (s.erase i) x else 0 := by
  have h : f = evaluate (coefficient f) := (funext (evaluate_coefficient f)).symm
  conv_lhs => rw [h]
  simp only [discreteDerivative, evaluate, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← mul_sub, mul_div_assoc]
  exact Finset.sum_congr rfl fun s _ => by
    change coefficient f s * discreteDerivative (character s) i x = _
    rw [discreteDerivative_character, mul_ite, mul_zero]

/-- A pair of values separated by `δ ≥ 0` forces variance at least `δ²/(2N)`, where `N`
is the number of equally weighted inputs. -/
theorem uniformVariance_ge_of_gap {α : Type*} [Fintype α] (f : α → ℝ)
    {x y : α} (hxy : x ≠ y) {δ : ℝ} (hδ : 0 ≤ δ) (hgap : δ ≤ |f x - f y|) :
    δ ^ 2 / (2 * (Fintype.card α : ℝ)) ≤ uniformVariance f := by
  classical
  have hN : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩ : 0 < Fintype.card α)
  have hsq : δ ^ 2 ≤ (f x - f y) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hδ hgap 2
  let d (z : α) := (f z - uniformMean f) ^ 2
  have hsum : d x + d y ≤ ∑ z, d z := by
    calc
      d x + d y = ∑ z ∈ ({x, y} : Finset α), d z := by simp [hxy]
      _ ≤ ∑ z, d z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => sq_nonneg _)
  have hpair : δ ^ 2 / 2 ≤ d x + d y := by
    dsimp [d]
    nlinarith [sq_nonneg (f x + f y - 2 * uniformMean f)]
  rw [uniformVariance, uniformMean, ← div_div]
  exact div_le_div_of_nonneg_right (hpair.trans hsum) hN.le

/-- Distinct values of a half-difference of Boolean predicate values are at least one half apart. -/
private theorem derivative_gap {f : SignCube ι → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1)
    (i : ι) {x y : SignCube ι} (hxy : discreteDerivative f i x ≠ discreteDerivative f i y) :
    1 / 2 ≤ |discreteDerivative f i x - discreteDerivative f i y| := by
  unfold discreteDerivative at hxy ⊢
  rcases hf (Function.update x i true) with hx₁ | hx₁ <;>
    rcases hf (Function.update x i false) with hx₂ | hx₂ <;>
    rcases hf (Function.update y i true) with hy₁ | hy₁ <;>
    rcases hf (Function.update y i false) with hy₂ | hy₂ <;>
    norm_num [hx₁, hx₂, hy₁, hy₂] at hxy <;>
    norm_num [hx₁, hx₂, hy₁, hy₂, abs_of_nonneg, abs_of_nonpos]

/-- A function of the second component of a Boolean product has the same uniform mean as on the
second component alone. -/
private theorem uniformMean_bool_prod {α : Type*} [Fintype α] (g : α → ℝ) :
    uniformMean (fun z : Bool × α => g z.2) = uniformMean g := by
  rw [uniformMean, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod]
  simp only [uniformMean, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, ← two_mul]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-- Uniform averaging is invariant under a bijective reindexing. -/
private theorem uniformMean_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) : uniformMean (fun x => g (e x)) = uniformMean g := by
  rw [uniformMean, uniformMean, Fintype.card_congr e, Equiv.sum_comp]

/-- For every finite cube and every `{0, 1}`-valued predicate, a nonconstant coordinate derivative
has variance at least `(1/4) / 2^n`. Dummy coordinates and predicates consisting of one literal
have constant derivatives and fall outside the hypothesis. -/
theorem discreteDerivative_variance_ge [Fintype ι] (f : SignCube ι → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (i : ι)
    (hne : ∃ x y, discreteDerivative f i x ≠ discreteDerivative f i y) :
    (1 : ℝ) / 4 / (2 : ℝ) ^ Fintype.card ι ≤ uniformVariance (discreteDerivative f i) := by
  obtain ⟨x, y, hxy⟩ := hne
  let e := Equiv.funSplitAt i Bool
  let g (z : SignCube {j : ι // j ≠ i}) := discreteDerivative f i (e.symm (false, z))
  have hfun (z : SignCube ι) : g (e z).2 = discreteDerivative f i z := by
    have h : e.symm (false, (e z).2) = Function.update z i false := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · change false = Function.update z i false i
        simp
      · funext j
        exact (Function.update_of_ne j.property false z).symm
    simp [g, h]
  have hgap : 1 / 2 ≤ |g (e x).2 - g (e y).2| := by
    simpa only [hfun] using derivative_gap hf i hxy
  have hne' : (e x).2 ≠ (e y).2 := fun h => hxy (by rw [← hfun x, ← hfun y, h])
  have hb := uniformVariance_ge_of_gap g hne' (by norm_num) hgap
  have hmean (k : ℝ → ℝ) :
      uniformMean (fun z => k (discreteDerivative f i z)) = uniformMean (fun z => k (g z)) := by
    simp only [← hfun]
    rw [uniformMean_equiv e (fun z => k (g z.2))]
    exact uniformMean_bool_prod (fun z => k (g z))
  have hvar : uniformVariance (discreteDerivative f i) = uniformVariance g := by
    have hm : uniformMean (discreteDerivative f i) = uniformMean g := hmean id
    unfold uniformVariance
    rw [hm]
    exact hmean (fun t => (t - uniformMean g) ^ 2)
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool, card_signCube] at hcard
  have hcardReal : (2 : ℝ) ^ Fintype.card ι =
      2 * (Fintype.card (SignCube {j : ι // j ≠ i}) : ℝ) := by exact_mod_cast hcard
  calc
    (1 : ℝ) / 4 / (2 : ℝ) ^ Fintype.card ι =
        (1 / 2 : ℝ) ^ 2 / (2 * (Fintype.card (SignCube {j : ι // j ≠ i}) : ℝ)) := by
      rw [hcardReal]
      norm_num
    _ ≤ _ := hvar.symm ▸ hb

end Qatlib.Foundations.BooleanFourier.CubeExpansion
