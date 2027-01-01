/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.MomentGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact real moments of a shifted power phase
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

/-- The phase polynomial obtained by a signed sample of
translates of the same degree-d monomial. -/
def polynomial (d : ℕ) : Nodes → ℝ[X]
  | [] => 0
  | a::as => a.2 • taylor a.1 (X^d) + polynomial d as

/-- No arrangement of shifts raises the degree. -/
theorem poly_degree (d : ℕ) (l : Nodes) : (polynomial d l).natDegree ≤ d := by
  induction l with
  | nil => simp [polynomial]
  | cons a as ih =>
    rw [polynomial]
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_smul_le _ _).trans (by simp)) ih

/-- The coefficient of power k in the signed sample polynomial
is the binomial factor times moment d−k. -/
theorem poly_coeff (d k : ℕ) (l : Nodes) :
    (polynomial d l).coeff k = (d.choose k:ℝ) * moment l (d-k) := by
  induction l with
  | nil => simp [polynomial,moment,sample]
  | cons a as ih =>
    rw [polynomial,coeff_add,ih,coeff_smul,taylor_coeff,smul_eq_mul,
      ← monomial_one_right_eq_X_pow,hasseDeriv_monomial,eval_monomial]
    simp only [moment,sample,List.map_cons,List.sum_cons]
    ring

/-- The phase mismatch with the target derivative. -/
def residual (d : ℕ) (l : Nodes) := polynomial d l - derivative ((X:ℝ[X])^d)

/-- A degree bound uniform over every list of sample sites. -/
theorem residual_degree (d : ℕ) (l : Nodes) : (residual d l).natDegree ≤ d := by
  exact (natDegree_sub_le _ _).trans (max_le (poly_degree d l)
    ((natDegree_derivative_le _).trans (by rw [natDegree_X_pow];omega)))

/-- The derivative has the single required moment at j=1.
All higher positive moments must vanish in an exact formula. -/
theorem derivative_coeff {d j : ℕ} (hj : 0 < j) (hd : j ≤ d) :
    (derivative ((X:ℝ[X])^d)).coeff (d-j) = (d.choose (d-j):ℝ)*wanted j := by
  rw [coeff_derivative,coeff_X_pow,wanted]
  by_cases he : j = 1
  · subst j
    rw [Nat.sub_add_cancel hd,ite_eq_left rfl,ite_eq_left rfl,
      Nat.choose_symm hd,Nat.choose_one_right,one_mul,mul_one]
    norm_cast
    omega
  rw [ite_eq_right (by omega),ite_eq_right he,mul_zero,zero_mul]

/-- Extracting a positive-order moment from the corresponding
coefficient of the mismatch polynomial. -/
theorem residual_coeff (l : Nodes) {d j : ℕ} (hj : 0 < j) (hd : j ≤ d) :
    (residual d l).coeff (d-j) =
      (d.choose (d-j):ℝ)*(moment l j - wanted j) := by
  rw [residual,coeff_sub,poly_coeff,derivative_coeff hj hd,Nat.sub_sub_self hd,mul_sub]

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
