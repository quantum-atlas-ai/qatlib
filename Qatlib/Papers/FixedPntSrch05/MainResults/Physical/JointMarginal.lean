/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.JointPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What is conditioned on a zero history and what is unconditional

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

/-- Projection onto the joint non-target after diffusion. The flag history
and data failure are two other events. -/
theorem joint_miss (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    mass (select M) false (live (select M) (joint (coin (1/2)) ψ) q) =
      (1 + mass M false ψ)/2 * (mass M false ψ)^(2*q) := by
  rw [mass,rejection _ (normalized half_coin.1 h),scale,half_gain M h,
    ← pow_mul,Nat.mul_comm q 2,mul_comm,← initial_reject M h]
  rfl

/-- On any branch on which an earlier flag was set, the data cannot be wrong. -/
theorem final_error (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    mass (readData M) false (live (select M) (joint (coin (1/2)) ψ) q) =
      mass M false ψ ^ (2*q+1) := by
  have hp : ∀ i, readData M i = false → select M i = false := by
    rintro ⟨b,i⟩ hi
    change M i = false at hi
    simp [select,hi]
  rw [← odd_error M h]
  simp only [result,output,certified hp,Finset.sum_const_zero,zero_add]

/-- The conditional failure is independent of the positive budget whenever
the all-zero history has nonzero weight. -/
theorem conditional_error (M : I → Bool) (h : Normalized ψ) (q : ℕ)
    (hs : 0 < total (live (select M) (joint (coin (1/2)) ψ) (q+1))) :
    let v := live (select M) (joint (coin (1/2)) ψ) (q+1)
    mass (readData M) false v / total v =
      2 * mass M false ψ ^ 3 / (1 + mass M false ψ) := by
  have he : 0 < 1 + mass M false ψ := by linarith [mass_nonneg M false ψ]
  dsimp only
  rw [div_eq_div_iff hs.ne' he.ne',final_error M h,no_exit M h,
    show 2*(q+1)+1 = 2*q+3 by omega,pow_add,pow_mul]
  ring

/-- The two strict differences hold for every positive budget and interior
error, even if there is only one target. -/
theorem strict_events (M : I → Bool) (h : Normalized ψ) (q : ℕ)
    (hl : 0 < mass M false ψ) (hu : mass M false ψ < 1) :
    let v := live (select M) (joint (coin (1/2)) ψ) (q+1)
    mass (readData M) false v < mass (select M) false v ∧ mass (select M) false v < total v := by
  dsimp only
  rw [final_error M h,joint_miss M h,no_exit M h,pow_succ,mul_comm (_ ^ (2*(q+1)))]
  constructor
  · exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · rw [pow_mul,pow_succ]
    exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right (by positivity)
      (by nlinarith only [hl,hu])) (by positivity)

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
