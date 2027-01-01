/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.VerifiedAnswer
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.StoppingLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# When do verified rather than guessed answers account for most successes?

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

/-- Verified mass at a positive budget n+1. -/
def certain (ε : ℝ) (n : ℕ) := 1 - (1+ε)/2 * (ε^2)^n

/-- Mass of a correct but unverified answer on the last measurement. -/
def guessed (ε : ℝ) (n : ℕ) := (ε^2)^n * (1+ε-2*ε^3)/2

/-- With a single query and an interior error, a strict majority of successful
answers come from the final unverified readout. -/
theorem first_minority (h₀ : 0 < ε) (h₁ : ε < 1) :
    certain ε 0 < guessed ε 0 := by
  have hp := mul_pos h₀ (show 0 < 1 - ε^2 by nlinarith)
  rw [certain,guessed,pow_zero]
  linarith

/-- At the first budget the verified fraction of successful answers has
a simple closed form. -/
theorem first_share (h₀ : 0 ≤ ε) (h₁ : ε < 1) :
    certain ε 0 / (1-ε^3) = 1/(2*(1+ε+ε^2)) := by
  rw [certain,pow_zero,div_eq_div_iff (by
    exact (sub_pos.mpr (pow_lt_one₀ h₀ h₁ (by decide : 3 ≠ 0))).ne') (by positivity)]
  ring

/-- From the second budget onward the verified advantage has this uniform
positive lower bound at any fixed ε below one. -/
theorem later_margin (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (n : ℕ) :
    (1-ε^2)*(1-ε^3) ≤ certain ε (n+1) - guessed ε (n+1) := by
  have hu : (ε^2)^(n+1) ≤ ε^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity)
      (pow_le_one₀ h₀ h₁))
  have h₃ : ε^3 ≤ 1 := pow_le_one₀ h₀ h₁
  have he := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1+ε-ε^3)
  unfold certain guessed
  linarith only [he]

/-- Thus the positive flags are the majority at every budget q≥2 whenever
success is possible. -/
theorem majority (h₀ : 0 ≤ ε) (h₁ : ε < 1) (n : ℕ) :
    guessed ε (n+1) < certain ε (n+1) := by
  apply sub_pos.mp
  refine lt_of_lt_of_le (mul_pos (sub_pos.mpr ?_) (sub_pos.mpr ?_)) (later_margin h₀ h₁.le n)
  · exact pow_lt_one₀ h₀ h₁ (by decide)
  · exact pow_lt_one₀ h₀ h₁ (by decide)

variable [Fintype I] [DecidableEq I] {ψ : QState I}

/-- Compare the two kinds of success inside the physical process. -/
theorem successful_split (M : I → Bool) (h : Normalized ψ) (n : ℕ) :
    let φ := joint (coin (1/2)) ψ
    exits (select M) φ (n+1) = certain (mass M false ψ) n ∧
    mass (readData M) true (live (select M) φ (n+1)) = guessed (mass M false ψ) n :=
  ⟨verified M h n,guess M h n⟩

/-- The certified share of all successes tends to one for attainable targets. -/
theorem asymptotic_share (M : I → Bool) (h : Normalized ψ) (hf : 0 < mass M true ψ) :
    Filter.Tendsto (fun q => exits (select M) (joint (coin (1/2)) ψ) q /
      result M true (coin (1/2)) ψ q) Filter.atTop (nhds 1) := by
  have hx := (Deferred.first_distribution (normalized half_coin.1 h)
    (Deferred.contracts h hf)).tendsto_sum_nat
  have hu : mass M false ψ < 1 := by rw [missed M h]; linarith
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (mass_nonneg M false ψ) hu
  have hf₀ : Filter.Tendsto (fun q : ℕ => mass M false ψ ^ (2*q+1)) Filter.atTop (nhds 0) :=
    hz.comp (Filter.tendsto_atTop.2 (fun b => by
      filter_upwards [Filter.eventually_ge_atTop b] with n hn
      omega))
  have hr : Filter.Tendsto (result M true (coin (1/2)) ψ) Filter.atTop (nhds 1) := by
    have he : ∀ q, result M true (coin (1/2)) ψ q = 1 - mass M false ψ^(2*q+1) := by
      intro q
      linarith only [result_total M half_coin.1 h q,odd_error M h q]
    rw [funext he]
    simpa using hf₀.const_sub 1
  change Filter.Tendsto (exits (select M) (joint (coin (1/2)) ψ)) _ _ at hx
  have hd := hx.div hr one_ne_zero
  rw [div_one] at hd
  exact hd

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
