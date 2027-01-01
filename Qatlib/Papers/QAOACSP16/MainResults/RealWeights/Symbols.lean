/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic
public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.IntegerTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer summands for grid scores

A grid point j contributes the signed integer 2j−N.
An attenuation 3⁻ˢᐟ² becomes a power of √3 after clearing the
common denominator 3ᴷ. The two integer components stay bounded
by N·3ᴷ per term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic

open Complexity.Table PredicateFour.CSPFamily PredicateFour.Typicality
open Pauli Grid

variable {N K s : ℕ} {B : ℝ}

/-- Signed numerator of the j-th grid point. -/
def digit (j : Fin (N+1)) : ℤ := 2 * (j.val:ℤ) - N

/-- The signed integer lies between −N and N. -/
theorem digit_bound (j : Fin (N+1)) : |digit j| ≤ (N:ℤ) := by
  unfold digit
  rw [abs_le]
  omega

/-- Clearing the scale B/N gives this numerator exactly. -/
theorem digit_eq (hB : 0 < B) (hN : 0 < N) (j : Fin (N+1)) :
    (digit j : ℝ) = N/B * weight B j := by
  unfold digit weight
  push_cast
  field_simp

/-- Clear the common ternary denominator in the product-state code. -/
theorem radius_eq (hs : s ≤ K) :
    (3:ℝ)^(K-s) * (Real.sqrt 3)^s = 3^K * radius^s := by
  have h : 3*radius = Real.sqrt 3 := by
    rw [radius]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [← h,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hs]

variable {V : Type}

/-- Integer parity and the fixed orientation of a term. -/
def signed (S : Finset V) (b : Bool) (x : V → Bool) : ℤ :=
  sign b * ∏ v ∈ S, sign (x v)

/-- The integer parity uses the same sign convention as the predicate tables. -/
theorem signed_eq (S : Finset V) (b : Bool) (x : V → Bool) :
    (signed S b x : ℝ) = sgn b * charFun S x := by
  have h (t) : (sign t : ℝ) = sgn t := by cases t <;> norm_num [sign]
  simp only [signed,Int.cast_mul,Int.cast_prod,h,charFun]

/-- A local contribution formed from a signed grid index and a parity. -/
def symbol (S : Finset V) (b : Bool) (s K : ℕ) (j : Fin (N+1)) (x : V → Bool) :=
  power ((3:ℤ)^(K-s) * digit j * signed S b x) s

/-- Interpretation as a common positive multiple of the true term. -/
theorem symbol_eq (S : Finset V) (b : Bool) (hs : s ≤ K) (hB : 0 < B)
    (hN : 0 < N) (j : Fin (N+1)) (x : V → Bool) :
    value (symbol S b s K j x) = (3^K * (N:ℝ)/B) *
      (sgn b * radius^s * weight B j * charFun S x) := by
  rw [symbol,power_value,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    digit_eq hB hN,signed_eq]
  calc
    _ = (3^(K-s) * (Real.sqrt 3)^s) * ((N:ℝ)/B * weight B j) *
        (sgn b * charFun S x) := by ring
    _ = _ := by rw [radius_eq hs];ring

/-- Both components of the local integer score have at most
the magnitude of the common scaling factor. -/
theorem symbol_bound (S : Finset V) (b : Bool) (hs : s ≤ K)
    (j : Fin (N+1)) (x : V → Bool) :
    |(symbol S b s K j x).1| ≤ 3^K*(N:ℤ) ∧
      |(symbol S b s K j x).2| ≤ 3^K*(N:ℤ) := by
  have h (b) : |sign b| = 1 := by cases b <;> norm_num [sign]
  have hq : |signed S b x| = 1 := by
    simp only [signed,abs_mul,Finset.abs_prod,h,Finset.prod_const_one,mul_one]
  have he : 3^s * |(3:ℤ)^(K-s) * digit j * signed S b x| ≤ 3^K*(N:ℤ) := by
    rw [abs_mul,hq,mul_one,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (3:ℤ)^(K-s)),
      ← mul_assoc,← pow_add,Nat.add_sub_of_le hs]
    exact mul_le_mul_of_nonneg_left (digit_bound j) (by positivity)
  exact ⟨(power_bound _ _).1.trans he,(power_bound _ _).2.trans he⟩

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic
