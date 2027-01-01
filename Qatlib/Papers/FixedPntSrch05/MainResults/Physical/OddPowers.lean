/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DecisionLaw
public import Qatlib.Papers.FixedPntSrch05.MainResults.GeneralAncilla
public import Qatlib.Papers.FixedPntSrch05.MainResults.ErrorScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The odd error powers of the actual two-ancilla search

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

open ErrorScaling GeneralAncilla

/-- The balanced coin has active probability one half. -/
theorem half_coin : Normalized (coin (1/2)) ∧ BornProb (coin (1/2)) true = 1/2 :=
  ⟨coin_unit (by constructor <;> norm_num),active (by norm_num)⟩

omit [DecidableEq I] in
/-- Original target probability as a function of the input data error. -/
theorem complement (M : I → Bool) (h : Normalized ψ) :
    mass M true ψ = 1 - mass M false ψ := by rw [missed M h,sub_sub_cancel]

omit [DecidableEq I] in
/-- The balanced joint target has exactly half the input target mass. -/
theorem half_joint (M : I → Bool) (h : Normalized ψ) :
    mass (select M) true (joint (coin (1/2)) ψ) = (1 - mass M false ψ)/2 := by
  rw [fraction,half_coin.2,complement M h]
  ring

omit [DecidableEq I] in
/-- The signed gain on a surviving component is the input error itself. -/
theorem half_gain (M : I → Bool) (h : Normalized ψ) :
    gain (select M) (joint (coin (1/2)) ψ) = mass M false ψ := by
  rw [gain,half_joint M h]
  ring

/-- Equation (6), including q=0 and both extreme input probabilities. -/
theorem odd_error (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    result M false (coin (1/2)) ψ q = mass M false ψ ^ (2*q+1) := by
  rw [law M half_coin.1 h,half_coin.2,complement M h,
    show 1 - 2 * (1/2 * (1 - mass M false ψ)) = mass M false ψ by ring,pow_succ,mul_comm]

/-- This identifies the existing scalar recurrence with the actual measurement experiment. -/
theorem physical_recursion (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    result M false (coin (1/2)) ψ q = fixedPointError (mass M false ψ) q := by
  rw [odd_error M h,fixedPointError_eq_pow]

/-- A biased ancilla yields the claimed general formula on the same experiment. -/
theorem biased (M : I → Bool) (h : Normalized ψ) (hr : r ∈ Set.Icc (0:ℝ) 1) (q : ℕ) :
    result M false (coin r) ψ q =
      mass M false ψ * (1 - 2*r*(1 - mass M false ψ))^(2*q) := by
  rw [law M (coin_unit hr) h,active hr.1,complement M h, ← mul_assoc (2:ℝ) r]

/-- The tunable experiment realizes the previously defined iteration. -/
theorem general_recursion (M : I → Bool) (h : Normalized ψ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (q : ℕ) :
    result M false (coin r) ψ q = generalError (mass M false ψ) r q := by
  rw [biased M h hr,generalError_eq_pow]

/-- Flipping the test interchanges which outcome is driven to zero. -/
theorem avoid (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    result (fun i => !(M i)) false (coin (1/2)) ψ q =
      (1 - mass M false ψ) ^ (2*q+1) := by
  rw [odd_error _ h,← complement M h]
  have he : keep (fun i => !(M i)) false ψ = keep M true ψ := by
    ext i
    cases hi : M i <;> simp [keep,hi]
  rw [mass,mass,he]

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
