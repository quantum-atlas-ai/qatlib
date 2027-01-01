/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Mean
import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

/-!
# Coordinate resampling on the finite cube
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Cube

open scoped BigOperators

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- Replace coordinates satisfying P with coordinates of the second input. -/
def splice (P : ι → Prop) [DecidablePred P] (a b : ι → Bool) : ι → Bool :=
  fun i => if P i then b i else a i

/-- Exchanging the selected coordinates is a bijection on pairs. -/
def exchange (P : ι → Prop) [DecidablePred P] :
    Equiv.Perm ((ι → Bool) × (ι → Bool)) where
  toFun z := (splice P z.1 z.2,splice P z.2 z.1)
  invFun z := (splice P z.1 z.2,splice P z.2 z.1)
  left_inv z := by
    apply Prod.ext <;> funext i <;> by_cases h : P i <;> simp [splice,h]
  right_inv z := by
    apply Prod.ext <;> funext i <;> by_cases h : P i <;> simp [splice,h]

/-- The expectation of a function on a finite product is an iterated average. -/
theorem product (f : ι × α → ℝ) : (𝔼 z, f z) = 𝔼 i, 𝔼 a, f (i,a) := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product Finset.univ Finset.univ f

variable [DecidableEq ι]

/-- Refreshing any selected coordinates of a uniform string preserves its law. -/
theorem refresh (P : ι → Prop) [DecidablePred P] (f : (ι → Bool) → ℝ) :
    (𝔼 a, 𝔼 b, f (splice P a b)) = 𝔼 a, f a := by
  have h := Fintype.expect_equiv (exchange P)
    (fun z => f (splice P z.1 z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [product,product] at h
  simpa only [Fintype.expect_const] using h

/-- Functions supported on complementary sets of independent signs have
factorized expectation. -/
theorem independent (P : ι → Prop) [DecidablePred P] (f g : (ι → Bool) → ℝ)
    (hf : ∀ a b, (∀ i, P i → a i = b i) → f a = f b)
    (hg : ∀ a b, (∀ i, ¬P i → a i = b i) → g a = g b) :
    (𝔼 a, f a * g a) = (𝔼 a, f a) * (𝔼 a, g a) := by
  rw [← refresh P (fun a => f a * g a)]
  have h (a b : ι → Bool) : f (splice P a b) * g (splice P a b) = f b * g a := by
    rw [hf (splice P a b) b (fun _ hi => ite_eq_left hi),
      hg (splice P a b) a (fun _ hi => ite_eq_right hi)]
  simp_rw [h,← Finset.expect_mul]
  rw [← Finset.mul_expect]

end Qatlib.Papers.QAOABddOcc14.MainResults.Cube
