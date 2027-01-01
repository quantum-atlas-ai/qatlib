/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Gap
public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Sign
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A finite integer sign comparison for the nonzero constant branch

Bertrand's bound gives a search interval linear in the coefficient mass.
For each fixed denominator and frequency list the lower threshold is a
single constant, not an input-dependent real-number query.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open scoped Nat
open Filter
open Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

/-- A fixed exponential and a linear mass factor eventually fit strictly
below the factorial residue gap. -/
theorem dominates {B : ℝ} (hb : 1 ≤ B) :
    ∃ K : ℕ, ∀ p : ℕ, K < p → (p : ℝ) * B^p < ((p-1)! : ℕ) := by
  have hp : 0 < 2*B := by linarith
  have h := (Real.summable_pow_div_factorial (2*B)).tendsto_atTop_zero
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (0 : ℝ) < (2*B)⁻¹ by positivity)))
  refine ⟨K, fun p hkp => ?_⟩
  have h₁ := hK (p-1) (by omega)
  have hf : (0 : ℝ) < ((p-1)! : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₂ := (div_lt_iff₀ hf).mp h₁
  calc
    _ ≤ (2 : ℝ)^p * B^p := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show p < 2^p from Nat.lt_two_pow_self).le
    _ = (2*B)^p := (mul_pow _ _ _).symm
    _ = 2*B * (2*B)^(p-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ < _ := by
      have e := mul_lt_mul_of_pos_left h₂ hp
      simpa only [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] using e

/-- The first prime above a positive threshold can be found by a bounded
integer search. -/
def nextPrime (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (n+1) (Nat.succ_ne_zero _))

/-- Search certificate, including an upper bound for the trial integers. -/
theorem prime_bound (n : ℕ) :
    (nextPrime n).Prime ∧ n + 1 < nextPrime n ∧ nextPrime n ≤ 2 * (n + 1) :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (n+1) (Nat.succ_ne_zero _))

/-- Multiplying the two integer outputs recovers the sign even if the
common denominator is negative. -/
theorem sign_product {x d y : ℝ} (h : |d*x-y| < |y|) : Same x (d*y) := by
  have he : 0 < x * (d*y) := by
    rw [← mul_assoc, mul_comm x d]
    rcases le_total 0 y with e|e
    · rw [abs_of_nonneg e, abs_lt] at h
      exact mul_pos (by linarith) (by linarith)
    rw [abs_of_nonpos e, abs_lt] at h
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rcases mul_pos_iff.mp he with e|e
  · exact Same.pos e.1 e.2
  exact Same.neg e.1 e.2

variable {ι : Type} [Fintype ι]

/-- The numerical output of the comparison uses only integer operators. -/
def integerValue (M N K : ℕ) (j : ι → ℕ) (a : ι → ℤ) : ℤ :=
  let p := nextPrime (K + mass a)
  denominator M N p * combine M N p j a

/-- Uniform comparison at all integer coefficient vectors of all lengths.
A fixed threshold K depends on the endpoint and the frequency cap alone. -/
theorem compare_constant {M : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1)
    (h₀ : 0 < M) (N : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] (j : ι → ℕ) (a : ι → ℤ),
      (∀ i, j i ≤ N) → constant j a ≠ 0 →
      Same (cosineSum θ j a) (integerValue M N K j a : ℝ) := by
  obtain ⟨B,hB,he⟩ := simultaneous hm N
  obtain ⟨L,hL⟩ := dominates hB
  let K := L + M + ((kernel M N).eval 0).natAbs
  refine ⟨K, ?_⟩
  intro ι inst j a hj ha
  let p := nextPrime (K + mass a)
  have hp : p.Prime := (prime_bound _).1
  have hn : K + mass a + 1 < p := (prime_bound _).2.1
  have hu : mass a < p := by omega
  have hl := gap hm hp h₀ (by unfold K at hn; omega)
    (show ((kernel M N).eval 0).natAbs < p by unfold K at hn; omega) j a hj ha hu
  rw [integerValue, Int.cast_mul]
  apply sign_product
  refine (combined_error j a hj (he p hp.pos)).trans_lt ?_
  refine lt_of_le_of_lt ?_ ((hL p (by unfold K at hn; omega)).trans_le hl)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu.le) (by positivity)

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
