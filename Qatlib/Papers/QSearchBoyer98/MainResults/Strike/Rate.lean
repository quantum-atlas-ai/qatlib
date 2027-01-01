/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Payoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A single global timeout with summable failure probabilities
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount


/-- One lookup cap set from N and the desired confidence scale q.
It never uses the number of solutions already found or still present. -/
def budget (N : ℕ) (q : ℝ) := ⌈19 * q * sqrt N⌉₊

/-- The cap itself is O(√N) for q fixed in advance. -/
theorem budget_le (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q) :
    (budget N q:ℝ) ≤ 20 * q * sqrt N := by
  have hs : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hp : 0 ≤ q := by linarith
  have he : 1 ≤ q*sqrt N := one_le_mul_of_one_le_of_one_le hq hs
  unfold budget
  linarith only [he,Nat.ceil_lt_add_one (by positivity : 0 ≤ 19*q*sqrt N)]

/-- Four expirations in a row give an inverse-square dependence on the
remaining number of solutions. -/
theorem miss_four (hN : 0 < N) (A : Finset (Fin N)) (hA : 0 < A.card)
    {q : ℝ} (hq : 0 < q) :
    miss A (budget N q) ^ 4 ≤ 1 / (q^4 * (A.card:ℝ)^2) := by
  have hl : 19*q*sqrt N ≤ (budget N q:ℝ) := Nat.le_ceil _
  have hp := miss_nonneg A (budget N q) hN
  have he := (mul_le_mul_of_nonneg_left hl hp).trans
    ((timeouts A (budget N q) hN).trans (charge_le A (budget N q) hN hA))
  have h : miss A (budget N q) ≤ 1/(q*sqrt A.card) := by
    field_simp at he ⊢
    linarith only [he]
  have hu := pow_le_pow_left₀ hp h 4
  rwa [div_pow,one_pow,mul_pow,show sqrt A.card ^ 4 = (A.card:ℝ)^2 by
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]] at hu

/-- A telescoping allowance for a false declaration of exhaustion. -/
def loss (q : ℝ) (r : ℕ) := 2/q^4 * ((r:ℝ)/(r+1:ℝ))

theorem loss_nonneg (q : ℝ) (r : ℕ) : 0 ≤ loss q r := by
  unfold loss
  positivity

theorem loss_le (q : ℝ) (r : ℕ) : loss q r ≤ 2/q^4 := by
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one (by positivity)]
  linarith

/-- Pay for the possible error at a residual count of r+1. -/
theorem loss_step {q : ℝ} (hq : 0 < q) (r : ℕ) :
    1 / (q^4 * ((r:ℝ)+1)^2) + loss q r ≤ loss q (r+1) := by
  unfold loss
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [Nat.cast_nonneg r (α := ℝ)]

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
