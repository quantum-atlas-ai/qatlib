/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Tangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Rational enclosures for the printed restart data
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


open Finset

/-- Factorial coefficients common to the sine and cosine certificates. -/
def term (x : ℝ) (d j : ℕ) := x^(2*j+d) / ((2*j+d).factorial:ℝ)

/-- The alternating-series estimate applies uniformly at the endpoints
of the intervals used in the numerical example. -/
theorem decreasing {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 5/4) (d : ℕ) :
    Antitone (term x d) := by
  refine antitone_nat_of_succ_le fun n => ?_
  let m := 2*n+d
  have hs : x^2 ≤ ((m:ℝ)+2)*((m:ℝ)+1) := by
    nlinarith [Nat.cast_nonneg m (α := ℝ)]
  have hb : ((m+2).factorial:ℝ) = ((m:ℝ)+2)*((m:ℝ)+1)*(m.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  unfold term
  rw [show 2*(n+1)+d = m+2 by unfold m;omega]
  change x^(m+2) / ((m+2).factorial:ℝ) ≤ x^m/(m.factorial:ℝ)
  rw [hb,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ x^m by positivity)) (by positivity : 0 ≤ (m.factorial:ℝ))).trans_eq
    (by ring)

/-- Finite signed sum with d=0 for cosine and d=1 for sine. -/
def partialSum (x : ℝ) (d l : ℕ) :=
  ∑ j ∈ range l, (-1:ℝ)^j * term x d j

/-- Check an enclosure against any alternating sum with these terms. -/
theorem enclosure {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ 5/4) (d k : ℕ)
    (he : HasSum (fun j => (-1:ℝ)^j * term x d j) y) :
    partialSum x d (2*k) ≤ y ∧ y ≤ partialSum x d (2*k+1) :=
  ⟨(decreasing hx hu d).alternating_series_le_tendsto he.tendsto_sum_nat k,
   (decreasing hx hu d).tendsto_le_alternating_series he.tendsto_sum_nat k⟩

theorem sine {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 5/4) :
    partialSum x 1 8 ≤ Real.sin x ∧ Real.sin x ≤ partialSum x 1 9 :=
  enclosure hx hu 1 4 (by simpa only [term,mul_div_assoc] using Real.hasSum_sin x)

theorem cosine {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 5/4) :
    partialSum x 0 8 ≤ Real.cos x ∧ Real.cos x ≤ partialSum x 0 9 :=
  enclosure hx hu 0 4
    (by simpa only [term,Nat.add_zero,mul_div_assoc] using Real.hasSum_cos x)

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
