/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Alternating enclosures for phases up to two radians
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
open Finset Optimal

/-- After skipping the first two terms the coefficients decrease
throughout the larger interval needed for the bias in failed trials. -/
theorem decreasing_tail (hx : 0 ≤ x) (hu : x ≤ 2) (d : ℕ) :
    Antitone (fun j => term x d (j+2)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  let m := 2*(n+2)+d
  have hl : 4 ≤ (m:ℝ) := by exact_mod_cast (show 4 ≤ m by unfold m;omega)
  have hs : x^2 ≤ ((m:ℝ)+2)*((m:ℝ)+1) := by nlinarith
  have hb : ((m+2).factorial:ℝ) = ((m:ℝ)+2)*((m:ℝ)+1)*(m.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  dsimp only [term]
  rw [show 2*(n+1+2)+d = m+2 by unfold m;omega]
  change x^(m+2) / ((m+2).factorial:ℝ) ≤ x^m/(m.factorial:ℝ)
  rw [hb,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ x^m by positivity)) (by positivity : 0 ≤ (m.factorial:ℝ))).trans_eq
    (by ring)

private theorem remainder (hx : 0 ≤ x) (hu : x ≤ 2) (d k : ℕ)
    (he : HasSum (fun j => (-1:ℝ)^j * term x d j) y) :
    partialSum x d (2+2*k) ≤ y ∧ y ≤ partialSum x d (2+(2*k+1)) := by
  let f (j : ℕ) := (-1:ℝ)^j * term x d j
  have hs := (hasSum_nat_add_iff' (f := f) 2).mpr he
  have hi (j : ℕ) : f (j+2) = (-1:ℝ)^j * term x d (j+2) := by
    simp [f,pow_add]
  simp_rw [hi] at hs
  have hl := (decreasing_tail hx hu d).alternating_series_le_tendsto hs.tendsto_sum_nat k
  have hh := (decreasing_tail hx hu d).tendsto_le_alternating_series hs.tendsto_sum_nat k
  change (∑ j ∈ range (2+2*k), f j) ≤ y ∧ y ≤ (∑ j ∈ range (2+(2*k+1)), f j)
  rw [sum_range_add,sum_range_add]
  simp_rw [Nat.add_comm 2,hi]
  constructor <;> linarith only [hl,hh]

/-- Lower and upper sine bounds, retaining six and seven terms. -/
theorem sine_bounds (hx : 0 ≤ x) (hu : x ≤ 2) :
    partialSum x 1 6 ≤ sin x ∧ sin x ≤ partialSum x 1 7 :=
  remainder hx hu 1 2 (by simpa only [term,mul_div_assoc] using Real.hasSum_sin x)

/-- An upper cosine bound on the same interval. -/
theorem cosine_upper (hx : 0 ≤ x) (hu : x ≤ 2) :
    cos x ≤ partialSum x 0 7 :=
  (remainder hx hu 0 2
    (by simpa only [term,Nat.add_zero,mul_div_assoc] using Real.hasSum_cos x)).2

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
