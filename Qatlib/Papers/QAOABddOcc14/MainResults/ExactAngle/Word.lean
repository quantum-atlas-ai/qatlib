/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Program
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Query
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Digits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial input and output heights for every projected test

A single exponent bounds the arithmetic on the coefficient tables. The
matrix in the cosine conversion, the list of tests and the threshold are
all fixed independently of the instance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial Hermite
open scoped Classical

/-- The common test degree for a particular fixed sign program. -/
def cap (t : Finset Test) := t.sup natDegree

/-- Every padded coefficient in the test list has a fixed program.
The same exponent bounds their integer magnitudes. -/
theorem uniform_program (t : Finset Test) :
    ∃ e : ℕ, ∀ u : ↥t, ∀ j ≤ cap t, (∃ k ≤ e, Program (u.val.coeff j) k) ∧
      ∀ {n D : ℕ} {A : E3Instance n}, A.BoundedOccurrence D →
        ((instantiate (cells D A) u.val).coeff j).natAbs ≤ budget D A.numEquations ^ e := by
  let S := t ×ˢ Finset.range (cap t + 1)
  choose k hk using fun z : Test × ℕ => compile (z.1.coeff z.2)
  let e := S.sup k
  refine ⟨e,fun u j hj => ?_⟩
  have h : k (u.val,j) ≤ e := Finset.le_sup (f := k)
    (Finset.mem_product.mpr ⟨u.property,Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)
  refine ⟨⟨_,h,hk (u.val,j)⟩,?_⟩
  intro n D A hb
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, test_coeff, Nat.cast_pow]
  exact ((hk (u.val,j)).bound (budget_two _ _) (cell_bound hb)).trans
    (pow_le_pow_right₀ ((show (1 : ℤ) ≤ 2 by decide).trans (budget_two _ _)) h)

/-- Sum of the magnitudes of the entries of a static integer matrix. -/
def matrixSize {d : ℕ} (U : Coefficients d) := ∑ j, ∑ i, (U i j).natAbs

/-- The sum, and any prefix of a row accumulator before cancellation,
has the expected linear bound. -/
theorem row_height {d B : ℕ} (U : Coefficients d) (q : ℤ[X])
    (h : ∀ i ≤ d, (q.coeff i).natAbs ≤ B)
    (j : Fin (d+1)) (s : Finset (Fin (d+1))) :
    (∑ i ∈ s, U i j * q.coeff i.val).natAbs ≤ (∑ i, (U i j).natAbs) * B := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, Finset.sum_mul, Nat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => Int.natCast_nonneg _))
  apply Finset.sum_le_sum
  intro i _
  rw [← Int.natCast_natAbs, Int.natAbs_mul]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (h _ (Nat.le_of_lt_succ i.isLt)))

/-- The mass driving the integer prime search is polynomially bounded. -/
theorem transform_bound {d B : ℕ} (U : Coefficients d) (q : ℤ[X])
    (h : ∀ i ≤ d, (q.coeff i).natAbs ≤ B) :
    mass (transform U q) ≤ matrixSize U * B := by
  rw [matrixSize, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => row_height U q h j Finset.univ

/-- Uniform upper endpoint of the bounded prime search on m equations. -/
def upper {d : ℕ} (D K e : ℕ) (U : Coefficients d) (m : ℕ) :=
  2 * (K + 6 * (matrixSize U * budget D m ^ e) + 1)

/-- The actual comparison is run on the shifted mass. -/
theorem query_prime {d e D m : ℕ} (K : ℕ) (U : Coefficients d) (q : ℤ[X])
    (h : ∀ i ≤ d, (q.coeff i).natAbs ≤ budget D m ^ e) :
    nextPrime (K + mass (weights (transform U q))) ≤ upper D K e U m := by
  rw [shift_mass]
  apply (prime_bound _).2.2.trans
  unfold upper
  gcongr
  exact transform_bound U q h

/-- A single bound for the number of magnitude bits in every projected
integer comparison on one input of length m. -/
theorem query_digits {d e D m : ℕ} (K : ℕ) (U : Coefficients d) (q : ℤ[X])
    (h : ∀ i ≤ d, (q.coeff i).natAbs ≤ budget D m ^ e) :
    let a := transform U q
    (integerValue (100*D) (2*d) K (shifted (pivot a)) (weights a)).natAbs <
      2^digits (scale (100*D) (2*d) (upper D K e U m)) := by
  apply (sign_bits _ _ _ _ _ (shift_degree _)).trans_le
  exact Nat.pow_le_pow_right (by decide) (scale_digits _ _ (query_prime K U q h))

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
