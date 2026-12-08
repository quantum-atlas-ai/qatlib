/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Fourier support of a translation-invariant fibre

[KuwakadoMorii2012], Section III-B, pp. 313–314, pairs terms in the
Hadamard sum of a translation-invariant fibre. We prove the vanishing
at an odd sign character by a permutation of the finite index set.
The statement concerns the support of a Fourier sum. It leaves the
sampling law inside that support and the complexity analysis open.

* [Conference paper](https://ieeexplore.ieee.org/document/6400943)
-/

namespace Qatlib.Papers.EvenMansour12

open scoped BigOperators

variable {A B : Type*} [Fintype A] [DecidableEq B]

/-- The unnormalized coefficient of a sign character on the fibre over an outcome. -/
def fibreCoefficient (f : A → B) (outcome : B) (sign : A → ℤ) : ℤ :=
  ∑ x, if f x = outcome then sign x else 0

/-- A fibre-preserving permutation that reverses every sign cancels the
coefficient. This is the term pairing in Section III-B. -/
theorem fibre_coefficient_eq_zero (f : A → B) (outcome : B) (sign : A → ℤ)
    (shift : A ≃ A) (hf : ∀ x, f (shift x) = f x)
    (hs : ∀ x, sign (shift x) = -sign x) :
    fibreCoefficient f outcome sign = 0 := by
  have hneg : fibreCoefficient f outcome sign = -fibreCoefficient f outcome sign := by
    unfold fibreCoefficient
    rw [← Finset.sum_neg_distrib]
    calc
      _ = ∑ x, (if f (shift x) = outcome then sign (shift x) else 0) :=
        (shift.sum_comp (fun x => if f x = outcome then sign x else 0)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [hf, hs]
        split <;> simp_all
  omega

/-- The two evaluations in the fibre calculation exchange under a shift of order two. -/
theorem paired_evaluation_invariant {X G : Type*} [AddCommGroup G]
    (p : X → G) (shift : X → X) (hshift : Function.Involutive shift)
    (offset : G) (x : X) :
    p (shift (shift x)) + p (shift x) + offset = p (shift x) + p x + offset := by
  rw [hshift x, add_comm (p x)]

end Qatlib.Papers.EvenMansour12
