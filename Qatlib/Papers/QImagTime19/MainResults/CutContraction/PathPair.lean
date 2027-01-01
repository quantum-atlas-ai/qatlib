/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Paths

@[expose] public section

/-!
# Matrix elements from a pair of histories

An expectation in the imaginary-time trajectory of
arXiv:1901.07653v3 can be evaluated by summing one history for the
bra and one for the ket. No time variable is interchanged with another.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix
open scoped ComplexConjugate

variable {A : Type} [Fintype A] [DecidableEq A]
  (U : ℕ → Matrix A A ℂ) (u : A → ℂ) (L : ℕ)

/-- Read out an arbitrary observable by its final matrix element,
without normalizing the two path weights yet. -/
def pairTerm (M : Matrix A A ℂ) (p : Path A L × Path A L) : ℂ :=
  conj (weight U u p.1) * weight U u p.2 * M (p.1 (Fin.last L)) (p.2 (Fin.last L))

/-- Sum over both paths with their common operator insertion. -/
def pairSum (M : Matrix A A ℂ) : ℂ := ∑ p, pairTerm U u L M p

private theorem endpoint_sum (f : A → ℂ) :
    ∑ a, endpoint U u L a * f a =
      ∑ p : Path A L, weight U u p * f (p (Fin.last L)) := by
  unfold endpoint
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem conjugate_sum (f : A → ℂ) :
    ∑ a, conj (endpoint U u L a) * f a =
      ∑ p : Path A L, conj (weight U u p) * f (p (Fin.last L)) := by
  unfold endpoint
  simp only [map_sum, apply_ite, map_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The doubled contraction coincides with the ordinary quadratic form
on the unnormalized endpoint vector. -/
theorem pairSum_eq (M : Matrix A A ℂ) :
    pairSum U u L M =
    ∑ a, conj (endpoint U u L a) * ∑ b, M a b * endpoint U u L b := by
  rw [pairSum, Fintype.sum_prod_type, conjugate_sum]
  refine sum_congr rfl fun p _ => ?_
  have h := endpoint_sum U u L (M (p (Fin.last L)))
  conv_rhs =>
    arg 2
    arg 2
    ext b
    rw [mul_comm]
  rw [h, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [pairTerm, mul_assoc]

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
