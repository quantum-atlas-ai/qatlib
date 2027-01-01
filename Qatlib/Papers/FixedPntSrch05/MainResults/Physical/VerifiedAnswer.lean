/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.OddPowers
public import Qatlib.Papers.FixedPntSrch05.MainResults.LastMeasurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Verified exits and the final probabilistic answer

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

open DeterministicProbability

omit [DecidableEq I] in
/-- The mass of the joint non-target immediately before the first query. -/
theorem initial_reject (M : I → Bool) (h : Normalized ψ) :
    mass (select M) false (joint (coin (1/2)) ψ) = (1 + mass M false ψ)/2 := by
  rw [missed _ (normalized half_coin.1 h),half_joint M h]
  ring

/-- Exact probability of all flag outcomes being zero. -/
theorem no_exit (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    total (live (select M) (joint (coin (1/2)) ψ) (q+1)) =
      (1 + mass M false ψ)/2 * (mass M false ψ ^ 2)^q := by
  rw [survival _ (normalized half_coin.1 h),initial_reject M h,half_gain M h]

/-- Equation (8) includes the last verified exit and excludes the final guess. -/
theorem verified (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    exits (select M) (joint (coin (1/2)) ψ) (q+1) =
      1 - (1 + mass M false ψ)/2 * (mass M false ψ ^ 2)^q := by
  rw [← no_exit M h]
  exact eq_sub_of_add_eq (exhaustive _ (normalized half_coin.1 h) _)

/-- The closed form used for deterministic success follows from the physical circuit. -/
theorem verified_prior (M : I → Bool) (h : Normalized ψ)
    (he : mass M false ψ < 1) (q : ℕ) :
    exits (select M) (joint (coin (1/2)) ψ) (q+1) =
      deterministicProbability (mass M false ψ) (q+1) := by
  rw [verified M h,deterministic_probability_eq _ (mass_nonneg _ _ _) he _ (by omega),
    show 2*(q+1) - 2 = 2*q by omega, pow_mul]
  ring

/-- A clean exit certifies the answer even when the original initial success is zero. -/
theorem certified_hit (M : I → Bool) (ψ : QState I) (a : QState Bool) (j : ℕ) :
    mass (readData M) true (halt (select M) (joint a ψ) j) =
      total (halt (select M) (joint a ψ) j) := by
  have hh := split_mass (readData M) (halt (select M) (joint a ψ) j)
  have hp : ∀ i, readData M i = false → select M i = false := by
    rintro ⟨b,i⟩ hi
    change M i = false at hi
    simp [select,hi]
  rwa [certified hp,zero_add] at hh

/-- The terminal success mass splits into the two disjoint ways to obtain the target. -/
theorem alternatives (M : I → Bool) (ψ : QState I) (a : QState Bool) (q : ℕ) :
    result M true a ψ q = exits (select M) (joint a ψ) q +
      mass (readData M) true (live (select M) (joint a ψ) q) := by
  simp only [result,output,certified_hit,exits]

/-- Success on the last probabilistic readout alone, valid also for ε=1. -/
theorem guess (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    let e := mass M false ψ
    mass (readData M) true (live (select M) (joint (coin (1/2)) ψ) (q+1)) =
      (e^2)^q * (1 + e - 2 * e^3)/2 := by
  have he := result_total M half_coin.1 h (q+1)
  rw [odd_error M h,alternatives,verified M h,show 2*(q+1)+1 = 2*q+3 by omega,
    pow_add,pow_mul] at he
  dsimp only
  linarith only [he]

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
