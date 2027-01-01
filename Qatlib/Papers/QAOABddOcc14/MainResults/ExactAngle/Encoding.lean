/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Optimum
public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Rational
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Integer tables for the exact one-angle search

A common positive denominator clears all local averages. Each entry only uses
the signed integer readout and a frequency computed on the local footprint.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open scoped BigOperators
open Polynomial Selection Incidence Readout

variable {n D : ℕ} {A : E3Instance n} {p : Triple n}

/-- Largest local truth table at occurrence bound D+1. -/
def rows (D : ℕ) : ℕ := 2 ^ (6 * D + 3)

/-- Common numerator multiplier for a row of a shorter truth table. -/
def copies (D : ℕ) (A : E3Instance n) (p : Triple n) : ℕ :=
  2 ^ (6 * D + 3 - (bits A p).card)

/-- This is an integer scaling of the row average. -/
theorem copies_card (hb : A.BoundedOccurrence D) (hp : p ∈ presentTriples A) :
    copies D A p * Fintype.card (Row A p) = rows D := by
  rw [copies, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, ← pow_add, bits,
    Nat.sub_add_cancel (footprint_card ((bounded_iff A D).mpr hb) hp)]
  rfl

/-- Integer readout on one local row. -/
def mark (x : Row A p) : ℤ := A.d p * E3Instance.clauseSign (extend x) p

/-- The signed factor in the physical expectation. -/
theorem cast_mark (x : Row A p) : (mark x : ℝ) = signed x := by
  simp only [mark, Int.cast_mul, signed, term, spin]

/-- The row factor is a sign at a present equation. -/
theorem mark_abs (hp : p ∈ presentTriples A) (x : Row A p) : |mark x| = 1 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_abs, Int.cast_one, cast_mark]
  rcases term_cases hp (extend x) with h|h <;> simp [signed, h]

/-- Convert any fixed polynomial table indexed by integer frequency into
one polynomial for the input. -/
def table (D : ℕ) (A : E3Instance n) (f : ℤ → ℤ[X]) : ℤ[X] :=
  ∑ p ∈ presentTriples A, C (copies D A p : ℤ) *
    ∑ x : Row A p, C (mark x) * f (localFreq x)

/-- The local rule really reads the physical frequency. -/
theorem freq_eq (hp : p ∈ presentTriples A) (x : Row A p) : localFreq x = freq x :=
  (local_frequency hp _).symm

/-- Transform any row sum to the common denominator. -/
theorem sum_scale (hb : A.BoundedOccurrence D) (hp : p ∈ presentTriples A)
    (f : Row A p → ℝ) :
    (copies D A p : ℝ) * ∑ x, f x = (rows D : ℝ) * 𝔼 x, f x := by
  have hc : (copies D A p : ℝ) * (Fintype.card (Row A p) : ℝ) = rows D := by
    exact_mod_cast copies_card hb hp
  have hn : (Fintype.card (Row A p) : ℝ) ≠ 0 := by positivity
  rw [Fintype.expect_eq_sum_div_card, ← hc, mul_assoc, mul_div_cancel₀ _ hn]

/-- Map an integer polynomial to a real polynomial, without an oracle
for instance-dependent real numbers. -/
def toReal (p : ℤ[X]) : ℝ[X] := p.map (algebraMap ℤ ℝ)

/-- All full real evaluations reduce to locally enumerated integer rows. -/
theorem table_eval (hb : A.BoundedOccurrence D) (f : ℤ → ℤ[X]) (z : ℝ) :
    (toReal (table D A f)).eval z =
      (rows D : ℝ) * ∑ p ∈ presentTriples A,
        𝔼 x : Row A p, signed x * (toReal (f (freq x))).eval z := by
  unfold table toReal
  rw [Finset.mul_sum, Polynomial.map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← sum_scale hb hp]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, eval_mul, eval_C,
    eval_finsetSum, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast, cast_mark, freq_eq hp]

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
