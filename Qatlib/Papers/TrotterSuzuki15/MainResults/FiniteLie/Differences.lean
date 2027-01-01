/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Potentials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial coefficients recovered by ordinary finite differences
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- The increment of P over a fixed spatial displacement. -/
def changeBy (P : ℝ[X]) (s : ℝ) := taylor s P - P

/-- One finite difference removes the highest power. -/
theorem difference_degree {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n+1) (s : ℝ) :
    (changeBy P s).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [changeBy,coeff_sub]
  by_cases he : k = P.natDegree
  · rw [he,coeff_taylor_natDegree,coeff_natDegree,sub_self]
  have ht : P.natDegree < k := by omega
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact ht),
    coeff_eq_zero_of_natDegree_lt ht,sub_self]

/-- Its top remaining coefficient is the leading derivative
coefficient multiplied by the displacement. -/
theorem difference_top {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n+1) (s : ℝ) :
    (changeBy P s).coeff n = ((n+1:ℕ):ℝ)*P.coeff (n+1)*s := by
  have hh : (hasseDeriv n P).natDegree < 2 :=
    (natDegree_hasseDeriv_le P n).trans_lt (by omega)
  rw [changeBy,coeff_sub,taylor_coeff,eval_eq_sum_range' hh]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hasseDeriv_coeff,
    Nat.one_add,Nat.choose_succ_self_right,Nat.choose_self,Nat.cast_one,one_mul,
    pow_zero,pow_one,mul_one]
  ring

/-- A linear polynomial has a constant increment equal to its
slope times the displacement. -/
theorem difference_linear {P : ℝ[X]} (h : P.natDegree ≤ 1) (s : ℝ) :
    changeBy P s = C (P.coeff 1*s) := by
  have hd := difference_degree (n := 0) h s
  have ht := difference_top (n := 0) h s
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),ht]
  norm_num

/-- Removing the top possible term produces the next lower
degree bound, including when the coefficient already vanishes. -/
theorem remove_degree {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n+1) :
    (P - P.coeff (n+1) • (X:ℝ[X])^(n+1)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub,coeff_smul,coeff_X_pow]
  by_cases he : n+1 = j
  · subst j
    simp
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  simp [Ne.symm he]

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
