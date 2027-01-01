/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Continuous
public import Qatlib.Papers.QAOACSP16.MainResults.Pauli.Tetrahedron
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compare scores in ℤ[√3] by integer arithmetic

Pauli product-state scores on the grid have a common positive
scale. After its removal, every comparison reduces to signs and
at most one comparison of integer squares.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic

/-- Integer coefficients of a+b√3. -/
abbrev Pair := ℤ × ℤ

/-- Interpretation of an integer pair. -/
def value (z : Pair) : ℝ := (z.1:ℝ) + z.2 * Real.sqrt 3

/-- Sign test using exclusively integers. -/
def nonnegative (z : Pair) :=
  if 0 ≤ z.1 then
    if 0 ≤ z.2 then true else decide (3*z.2^2 ≤ z.1^2)
  else
    if 0 ≤ z.2 then decide (z.1^2 ≤ 3*z.2^2) else false

/-- Exact comparison of two scores. -/
def le (x y : Pair) := nonnegative (y-x)

/-- Soundness of the integer test in all four quadrants. -/
theorem nonnegative_iff (z : Pair) : nonnegative z = true ↔ 0 ≤ value z := by
  have h : ((z.2:ℝ)*Real.sqrt 3)^2 = 3*(z.2:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),mul_comm]
  unfold nonnegative value
  by_cases ha : 0 ≤ z.1
  · have ha' : (0:ℝ) ≤ z.1 := by exact_mod_cast ha
    rw [ite_eq_left ha]
    by_cases hb : 0 ≤ z.2
    · rw [ite_eq_left hb]
      exact iff_of_true rfl (add_nonneg ha' (by positivity))
    · have hb' : (z.2:ℝ)*Real.sqrt 3 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hb) (by positivity)
      rw [ite_eq_right hb,decide_eq_true_eq]
      have hs := sq_le_sq₀ (neg_nonneg.mpr hb') ha'
      rw [neg_sq,h] at hs
      rw [← neg_le_iff_add_nonneg,← hs]
      exact_mod_cast Iff.rfl
  · have ha' : (z.1:ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
    rw [ite_eq_right ha]
    by_cases hb : 0 ≤ z.2
    · rw [ite_eq_left hb,decide_eq_true_eq]
      have hs := sq_le_sq₀ (neg_nonneg.mpr ha'.le) (by positivity : 0 ≤ (z.2:ℝ)*Real.sqrt 3)
      rw [neg_sq,h] at hs
      rw [← neg_le_iff_add_nonneg',← hs]
      exact_mod_cast Iff.rfl
    · have hb' : (z.2:ℝ)*Real.sqrt 3 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hb) (by positivity)
      rw [ite_eq_right hb]
      exact iff_of_false (by decide) (by linarith only [ha',hb'])

/-- Integer score comparisons respect the true order, including ties. -/
theorem le_iff (x y : Pair) : le x y = true ↔ value x ≤ value y := by
  rw [le,nonnegative_iff]
  simp only [value,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  constructor <;> intro h <;> linarith

/-- Repeated multiplication by √3 uses swaps and a factor of three. -/
def power (a : ℤ) : ℕ → Pair
  | 0 => (a,0)
  | n+1 => let y := power a n; (3*y.2,y.1)

/-- The interpreted pair performs the required power exactly. -/
theorem power_value (a : ℤ) (s : ℕ) :
    value (power a s) = (a:ℝ) * (Real.sqrt 3)^s := by
  induction s with
  | zero => simp [power,value]
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← ih,power]
    simp only [value,Int.cast_mul,Int.cast_ofNat]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    linear_combination -(↑(power a n).2 : ℝ) * h

/-- Both integer components have a uniform magnitude bound. -/
theorem power_bound (a : ℤ) (s : ℕ) :
    |(power a s).1| ≤ 3^s*|a| ∧ |(power a s).2| ≤ 3^s*|a| := by
  induction s with
  | zero => simp [power]
  | succ n ih =>
    simp only [power,pow_succ,abs_mul]
    norm_num
    constructor <;> linarith [ih.1,ih.2,abs_nonneg (power a n).1]

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic
