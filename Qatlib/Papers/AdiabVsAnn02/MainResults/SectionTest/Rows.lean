/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact finite rows of a lower Hermite section

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

/-- Integer row data with the two distinct residual cutoffs. The border
is included only for a second-level test. -/
def row (P : Digits) (E : ℤ) (m : ℕ) (q : Bool) (v : List ℤ) (j : ℕ) : Term :=
  ⟨if j < m+2 then P.main E j else 0,
    if j < m+2 then (if q then read v j else 0) else 0,
    if j < m+1 then leftScale j else 0,
    if j < m then P.rightScale j else 0,
    P.width,tiltNum,P.width*(j+1),
    P.width^2,P.width^2*(2*j+1)-P.shift*den,P.width^2*(j+1)*(j+2)⟩

/-- Put the linear constraint in ordinary occupation coordinates. -/
def restriction (m : ℕ) (v : List ℤ) (f : ℕ → ℝ) :=
  ∑ j ∈ range (m+2), (read v j:ℝ)*(f j/√(fac j))

/-- The functional has finite support and is continuous in each
coefficient. No boundedness of the whole sequence is needed. -/
theorem restriction_row (m : ℕ) (v : List ℤ) : RowTest (restriction m v) := by
  constructor
  · intro x y f g
    simp only [restriction,mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  intro U F f h
  exact tendsto_finsetSum _ fun i _ => ((h i).div_const _).const_mul _

/-- Factorial denominators cancel the change of coordinates on all
indices contributing to the border. -/
theorem restriction_amplitude (m : ℕ) (v : List ℤ) (f : ℕ → ℝ) :
    restriction m v (amplitude f) =
      ∑ j ∈ range (m+2), (read v j:ℝ)*f (j+2) := by
  refine sum_congr rfl fun j _ => ?_
  rw [amplitude,mul_div_cancel_left₀ _ (sqrt_pos.mpr (fac_pos j)).ne']

/-- Real evaluation of the row with the three cutoffs left explicit. -/
theorem row_bound (P : Digits) (E : ℤ) (m : ℕ) (q : Bool) (v : List ℤ)
    (f : ℕ → ℝ) (j : ℕ) (z : ℝ) :
    (row P E m q v j).bound f j z =
      (if j < m+2 then (P.main E j:ℝ)*f (j+2)^2 else 0)+
      (if j < m+2 then (if q then 2*z else 0)*(read v j:ℝ)*f (j+2) else 0)+
      (if j < m+1 then (leftScale j:ℝ)*P.left j f^2 else 0)+
      (if j < m then (P.rightScale j:ℝ)*P.right j f^2 else 0) := by
  simp only [row,Term.bound,Term.value,Digits.left,Digits.right,Int.cast_ite,Int.cast_mul,
    Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_zero,Int.cast_one,Int.cast_ofNat,
    Int.cast_natCast]
  simp only [ite_mul,mul_ite,mul_zero,zero_mul]
  split_ifs <;> ring

/-- Only the prescribed prefix contributes to a row sum. -/
theorem prefix_sum (h : m ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ range n, if j < m then f j else 0) = ∑ j ∈ range m, f j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
