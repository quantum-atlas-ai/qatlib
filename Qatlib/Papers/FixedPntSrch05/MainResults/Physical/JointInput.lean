/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.StopHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Preparing the source and the first ancilla in the joint search space

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- The first ancilla selects whether the register is queried. -/
def select (M : I → Bool) (x : Bool × I) : Bool := x.1 && M x.2

/-- The terminal measurement discards the ancillas and tests only the data. -/
def readData (M : I → Bool) (x : Bool × I) : Bool := M x.2

/-- Tensor product in the paper's ancilla-register order. -/
def joint (a : QState Bool) (ψ : QState I) : QState (Bool × I) :=
  fun x => a x.1 * ψ x.2

omit [Fintype I] in
/-- The joint Born law factors on every basis state. -/
theorem factor (a : QState Bool) (ψ : QState I) (b : Bool) (i : I) :
    BornProb (joint a ψ) (b,i) = BornProb a b * BornProb ψ i := by
  simp only [joint,BornProb,norm_mul,mul_pow]

/-- The joint input has unit norm for arbitrary phases on both factors. -/
theorem normalized {a : QState Bool} (ha : Normalized a) (h : Normalized ψ) :
    Normalized (joint a ψ) := by
  unfold Normalized at *
  simp only [Fintype.sum_prod_type,joint,norm_mul,mul_pow,← Finset.mul_sum,h,mul_one,ha]

/-- The effective target probability equals the active weight times the original
target probability, for any subset of basis states. -/
theorem fraction (M : I → Bool) (a : QState Bool) (ψ : QState I) :
    mass (select M) true (joint a ψ) = BornProb a true * mass M true ψ := by
  rw [mass_sum,Fintype.sum_prod_type,Fintype.sum_bool,mass_sum,Finset.mul_sum]
  simp only [select,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,
    Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases M i <;> simp [factor]

/-- Discarding an independently prepared normalized ancilla preserves each
data-event probability. -/
theorem data_mass (M : I → Bool) {a : QState Bool} (ha : Normalized a) (ψ : QState I)
    (b : Bool) :
    mass (readData M) b (joint a ψ) = mass M b ψ := by
  rw [mass_sum,Fintype.sum_prod_type,mass_sum]
  conv_rhs => rw [← one_mul (∑ i, if M i = b then BornProb ψ i else 0),
    ← bornProb_sum_eq_one ha,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : M i = b <;> simp [readData,hi,factor]

/-- A tunable active amplitude. The endpoints are legitimate basis states. -/
def coin (r : ℝ) : QState Bool :=
  fun b => if b then (Real.sqrt r : ℂ) else (Real.sqrt (1-r) : ℂ)

/-- The active probability of the adjustable ancilla is exactly r. -/
theorem active (hr : 0 ≤ r) : BornProb (coin r) true = r := by
  simp [coin,BornProb,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt hr]

/-- Both ancilla amplitudes together have unit weight. -/
theorem coin_unit (hr : r ∈ Set.Icc (0:ℝ) 1) : Normalized (coin r) := by
  have hl := sub_nonneg.mpr hr.2
  simp [Normalized,coin,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt hr.1,Real.sq_sqrt hl]

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
