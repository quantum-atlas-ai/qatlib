/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Int.Lemmas

/-!
# Signed finite marginals

Integer-valued weights are summed along an explicit list. Additivity and interchange of two such
sums allow a neighboring factor to be contracted without requiring the weights to be nonnegative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.FiniteCertCore.SignedMarginal

/-- Sum an integer polynomial coefficient over a finite coordinate list. -/
def marginal {I : Type} (f : I → Int) : List I → Int
  | [] => 0
  | x :: xs => f x + marginal f xs

/-- A coordinate-independent multiplier passes through the marginal. -/
theorem marginal_mul {I : Type} (f : I → Int) (c : Int) (xs : List I) :
    marginal (fun x => f x * c) xs = marginal f xs * c := by
  induction xs with
  | nil => simp [marginal]
  | cons x xs ih => simp [marginal, ih, Int.add_mul]

/-- The marginal commutes with addition of two integrands. -/
theorem marginal_add {I : Type} (f g : I → Int) (xs : List I) :
    marginal (fun x => f x + g x) xs = marginal f xs + marginal g xs := by
  induction xs with
  | nil => simp [marginal]
  | cons x xs ih => simp [marginal, ih, Int.add_assoc, Int.add_left_comm]

/-- Two successive finite marginals commute, even with signed weights. -/
theorem marginal_swap {I J : Type} (f : I → J → Int) (xs : List I) (ys : List J) :
    marginal (fun y => marginal (fun x => f x y) xs) ys =
      marginal (fun x => marginal (f x) ys) xs := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [marginal] using ih
  | cons x xs ih =>
    change marginal (fun y => f x y + marginal (fun z => f z y) xs) ys =
      marginal (f x) ys + marginal (fun z => marginal (f z) ys) xs
    rw [marginal_add, ih]

/-- Eliminating the first coordinate of two incident factors and then the
second coordinate gives exactly the joint finite weighted polynomial moment. -/
theorem marginal_step {I J : Type} (xs : List I) (ys : List J)
    (left : I → Int) (edge : I → J → Int) (right : J → Int) :
    marginal (fun y => marginal (fun x => left x * edge x y) xs * right y) ys =
      marginal (fun x => marginal (fun y => left x * edge x y * right y) ys) xs := by
  have aux : ∀ y, marginal (fun x => left x * edge x y) xs * right y =
      marginal (fun x => left x * edge x y * right y) xs := by
    intro y
    exact (marginal_mul (fun x => left x * edge x y) (right y) xs).symm
  simp only [aux]
  exact marginal_swap (fun x y => left x * edge x y * right y) xs ys

end Qatlib.Foundations.FiniteCertCore.SignedMarginal
