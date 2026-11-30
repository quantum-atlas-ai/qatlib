/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Majority phase on fresh test registers

The joint amplitudes are products, as obtained from fresh registers conditioned on a fixed
candidate. An odd majority takes the phase corresponding to the reported Boolean value.
A tilted product sum bounds the error uniformly in the candidate and record alphabet.
-/

open scoped BigOperators

namespace Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {Ω : Type*}

/-- The product of amplitudes in independently prepared registers, in the record basis. -/
noncomputable def freshState {n : ℕ} (v : EuclideanSpace ℂ Ω) :
    EuclideanSpace ℂ (Fin n → Ω) :=
  WithLp.toLp 2 fun x => ∏ i, v (x i)

/-- The number of true readouts in a record. -/
def trueCount {n : ℕ} (read : Ω → Bool) (x : Fin n → Ω) : ℕ :=
  ∑ i, if read (x i) then 1 else 0

/-- The strict majority bit. Odd record lengths exclude ties. -/
def majority {n : ℕ} (read : Ω → Bool) (x : Fin n → Ω) : Bool :=
  decide (n < 2 * trueCount read x)

/-- The diagonal sign associated with a reported bit. -/
def bitSign (b : Bool) : ℂ := if b then -1 else 1

/-- The true count for the complemented readout plus the original true count is the length. -/
theorem true_count_not_add {n : ℕ} (read : Ω → Bool) (x : Fin n → Ω) :
    trueCount (fun y => !(read y)) x + trueCount read x = n := by
  rw [trueCount, trueCount, ← Finset.sum_add_distrib]
  trans ∑ _i : Fin n, (1 : ℕ)
  · apply Finset.sum_congr rfl
    intro i _
    cases read (x i) <;> decide
  · simp

/-- A wrong majority in 2r + 1 trials requires at least r + 1 wrong readouts. -/
theorem wrong_majority_count (r : ℕ) (read : Ω → Bool) (b : Bool)
    (x : Fin (2 * r + 1) → Ω) (h : majority read x ≠ b) :
    r + 1 ≤ trueCount (fun y => decide (read y ≠ b)) x := by
  cases b
  · simp [majority] at h
    simpa using (show r + 1 ≤ trueCount read x by omega)
  · simp [majority] at h
    have hc := true_count_not_add read x
    have hle : r + 1 ≤ trueCount (fun y => !(read y)) x := by omega
    simpa using hle

variable [Fintype Ω]

/-- The squared norm of a fresh tensor state is a power of the one-copy squared norm. -/
theorem fresh_state_norm_sq {n : ℕ} (v : EuclideanSpace ℂ Ω) :
    ‖freshState (n := n) v‖ ^ 2 = (‖v‖ ^ 2) ^ n := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [freshState, PiLp.toLp_apply, norm_prod, ← Finset.prod_pow]
  exact (Fintype.sum_pow (fun y => ‖v y‖ ^ 2) n).symm

/-- For a normalized test with error at most one third, odd majority on fresh registers
has error at most (2/3)(8/9)^r. -/
theorem fresh_majority_error (r : ℕ) (read : Ω → Bool) (b : Bool)
    (v : EuclideanSpace ℂ Ω) (hv : ‖v‖ = 1)
    (herr : ∑ y, (if read y ≠ b then ‖v y‖ ^ 2 else 0) ≤ (1 : ℝ) / 3) :
    ∑ x : Fin (2 * r + 1) → Ω,
        (if majority read x ≠ b then ‖freshState v x‖ ^ 2 else 0) ≤
      (2 : ℝ) / 3 * (8 / 9) ^ r := by
  let w (y : Ω) := ‖v y‖ ^ 2
  let tilt (y : Ω) := (if read y ≠ b then (2 : ℝ) else 1) * w y
  have hw : ∑ y, w y = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
  have ht : ∑ y, tilt y ≤ 4 / 3 := by
    have heq : ∑ y, tilt y = (∑ y, w y) + ∑ y, (if read y ≠ b then w y else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : read y ≠ b <;> simp [tilt, hy, two_mul]
    rw [heq, hw]
    linarith
  have hpoint (x : Fin (2 * r + 1) → Ω) :
      (2 : ℝ) ^ (r + 1) * (if majority read x ≠ b then ‖freshState v x‖ ^ 2 else 0)
        ≤ ∏ i, tilt (x i) := by
    by_cases hx : majority read x ≠ b
    · have hh := wrong_majority_count r read b x hx
      simp only [tilt, Finset.prod_mul_distrib, ite_eq_left hx, freshState, PiLp.toLp_apply,
        norm_prod, ← Finset.prod_pow]
      have hp : (∏ i, (if read (x i) ≠ b then (2 : ℝ) else 1)) =
          (2 : ℝ) ^ trueCount (fun y => decide (read y ≠ b)) x := by
        rw [trueCount, ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : read (x i) ≠ b <;> simp [hi]
      rw [hp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hh)
        (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    · simp only [ite_eq_right hx, mul_zero]
      exact Finset.prod_nonneg fun i _ => mul_nonneg
        (by split <;> norm_num) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint x)
  rw [← Finset.mul_sum, ← Fintype.sum_pow tilt] at hsum
  have hbound := hsum.trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun y _ => mul_nonneg (by split <;> norm_num) (sq_nonneg _)) ht _)
  have hpos : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  apply le_of_mul_le_mul_left _ hpos
  refine hbound.trans_eq ?_
  rw [pow_succ (2 : ℝ) r, pow_succ (4 / 3 : ℝ) (2 * r), pow_mul]
  have hbase : (4 / 3 : ℝ) ^ 2 = 2 * (8 / 9) := by norm_num
  rw [hbase, mul_pow]
  ring

end Qatlib.Concepts.AmplitudeSearch.RobustVerify
