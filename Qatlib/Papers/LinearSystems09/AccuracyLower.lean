/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Logic.Function.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice
import Mathlib.Tactic
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Accuracy dependence and exact counting

The functions `countingProbability` and `exactCountingPrecision` describe an exact-counting
precision scale for the linear-systems lower-bound argument in [HarrowHassidimLloyd2009]. The
module proves separation and uniqueness of counts at this precision and derives an exponent
constraint from an assumed eventual runtime bound.

## Main statements

* `exact_count_unique`: Shows that sufficiently accurate probability estimates determine the
  count.
* `source_theorem6_exact_counting_lower_bound`: Derives `1 ≤ α + β` from the stated counting
  lower bound.

## References

* [Harrow et al., 2009][HarrowHassidimLloyd2009]
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.LinearSystems09.AccuracyLower

open Qatlib.Foundations.PureStateMath

/-- The runtime model `2^(α * n) * 2^(β * n)` for the exact-counting accuracy argument. -/
noncomputable def estimationRuntime (α β : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (α * (n : ℝ)) * (2 : ℝ) ^ (β * (n : ℝ))

/-- If `estimationRuntime α β n` is eventually at least `2^n`, then `1 ≤ α + β`, giving the
exponent constraint used in Theorem 6 of [HarrowHassidimLloyd2009]. -/
theorem source_theorem6_exact_counting_lower_bound (α β : ℝ)
    (hcounting : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (n : ℝ) ≤ estimationRuntime α β n) :
    1 ≤ α + β := by
  rw [Filter.eventually_atTop] at hcounting
  obtain ⟨N, hN⟩ := hcounting
  set n : ℕ := max N 1 with hn
  have hNn : N ≤ n := le_max_left N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hb := hN n hNn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hcomb : (2 : ℝ) ^ (α * (n : ℝ)) * (2 : ℝ) ^ (β * (n : ℝ))
      = (2 : ℝ) ^ ((α + β) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [estimationRuntime, hcomb] at hb
  have hmono : (n : ℝ) ≤ (α + β) * (n : ℝ) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hb
  have hmul : (n : ℝ) * 1 ≤ (n : ℝ) * (α + β) := by
    nlinarith [hmono]
  nlinarith [hmul, hnpos]

/-- The probability `C / 2^n` associated with a count `C` among `2^n` possibilities. -/
noncomputable def countingProbability (n C : ℕ) : ℝ := (C : ℝ) / (2 : ℝ) ^ n

/-- The precision `1 / 2^(2 * n)` used to recover an exact count from a probability estimate. -/
noncomputable def exactCountingPrecision (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (2 * n)

/-- Distinct counts between zero and `2^n` have probabilities separated by at least `1 / 2^n`,
as used in Theorem 6 of [HarrowHassidimLloyd2009]. -/
theorem countingProbability_separation {n C D : ℕ} (_hC : C ≤ 2 ^ n)
    (_hD : D ≤ 2 ^ n) (hne : C ≠ D) :
    (1 : ℝ) / (2 : ℝ) ^ n ≤
      |countingProbability n C - countingProbability n D| := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hCD : (1 : ℝ) ≤ |(C : ℝ) - (D : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 : (C : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (D : ℝ) - (C : ℝ))]
      linarith
    · have h1 : (D : ℝ) + 1 ≤ (C : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (C : ℝ) - (D : ℝ))]
      linarith
  have hdiff : countingProbability n C - countingProbability n D
      = ((C : ℝ) - (D : ℝ)) / (2 : ℝ) ^ n := by
    unfold countingProbability
    ring
  rw [hdiff, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hCD hden.le

/-- For `n ≥ 2`, two counts whose probabilities are both within `exactCountingPrecision n` of
the same estimate must coincide [HarrowHassidimLloyd2009]. -/
theorem exact_count_unique {n : ℕ} (hn : 2 ≤ n) {C D : ℕ} (hC : C ≤ 2 ^ n)
    (hD : D ≤ 2 ^ n) (p : ℝ)
    (hpC : |p - countingProbability n C| ≤ exactCountingPrecision n)
    (hpD : |p - countingProbability n D| ≤ exactCountingPrecision n) :
    C = D := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  by_contra hne
  have hsep := countingProbability_separation hC hD hne
  have htri : |countingProbability n C - countingProbability n D| ≤
      2 * exactCountingPrecision n := by
    have h1 : |countingProbability n C - countingProbability n D|
        = |(countingProbability n C - p) + (p - countingProbability n D)| := by
      congr 1
      ring
    rw [h1]
    calc |(countingProbability n C - p) + (p - countingProbability n D)|
        ≤ |countingProbability n C - p| + |p - countingProbability n D| := abs_add_le _ _
      _ ≤ exactCountingPrecision n + exactCountingPrecision n := by
          have h1 : |countingProbability n C - p| ≤ exactCountingPrecision n := by
            rw [abs_sub_comm]
            exact hpC
          linarith
      _ = 2 * exactCountingPrecision n := by ring
  have hprec : 2 * exactCountingPrecision n < (1 : ℝ) / (2 : ℝ) ^ n := by
    have h2n : (2 : ℝ) < (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) (by omega)
    unfold exactCountingPrecision
    rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
      rw [← pow_add]
      congr 1
      omega]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) hden]
    nlinarith [hden, h2n, mul_pos hden (by linarith : (0 : ℝ) < (2 : ℝ) ^ n - 2)]
  linarith

/-- The logarithm of the reciprocal exact-counting precision is `2 * n * log 2`
[HarrowHassidimLloyd2009]. -/
theorem exact_counting_precision_log (n : ℕ) :
    Real.log (1 / exactCountingPrecision n) = 2 * (n : ℝ) * Real.log 2 := by
  unfold exactCountingPrecision
  rw [one_div_one_div, Real.log_pow]
  push_cast
  ring

/-- The logarithm of the exact-counting precision is `-(2 * n * log 2)`
[HarrowHassidimLloyd2009]. -/
theorem exact_counting_precision_log_neg (n : ℕ) :
    Real.log (exactCountingPrecision n) = -(2 * (n : ℝ) * Real.log 2) := by
  have h : exactCountingPrecision n = (1 / exactCountingPrecision n)⁻¹ := by
    rw [one_div, inv_inv]
  rw [h, Real.log_inv, exact_counting_precision_log]

/-- Data for a matrix-inversion estimation instance: a Hermitian matrix, an input vector, and a
positive parameter recording a condition bound. -/
structure MatrixInversionEstimationInstance (N : ℕ) where

  A : Matrix (Fin N) (Fin N) ℂ

  herm : A.IsHermitian

  b : QState (Fin N)

  conditionBound : ℝ

  conditionBound_pos : 0 < conditionBound

end Qatlib.Papers.LinearSystems09.AccuracyLower
