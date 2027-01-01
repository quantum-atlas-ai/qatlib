/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.LowBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform comparison of the local occupation and source length scales
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

variable {n p : ℕ} {C t ε : ℝ}

/-- A local cutoff of n≥1 needs at most 15n as the short-arc
quadratic allowance. -/
theorem allowance_le (hn : 0 < n) : allowance n ≤ 15*n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold allowance
  linarith

/-- The source-regime condition for the local cutoff implies
the condition used by the schedule with half the error budget. -/
theorem cutoff_regime (hc : 1 ≤ C) (ht : 0 ≤ t) (he : 0 < ε)
    (h : ε ≤ (n:ℝ)*t) : ε/2 ≤ C*allowance n*t := by
  have hn : (n:ℝ) ≤ allowance n := by unfold allowance;linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := hn.trans (le_mul_of_one_le_left (allowance_pos n).le hc)
  exact (half_le_self he.le).trans (h.trans (mul_le_mul_of_nonneg_right hm ht))

/-- At half precision and a scaled short-arc height the equivalent
source shape costs at most the extra factor 30C uniformly in p. -/
theorem cutoff_shape (hp : 0 < p) (hn : 0 < n) (hc : 1 ≤ C)
    (ht : 0 ≤ t) (he : 0 < ε) :
    Fock.shape p (C*allowance n) t (ε/2) ≤ 30*C*Fock.shape p n t ε := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hc' := zero_lt_one.trans_le hc
  let a := 1/(2*(p:ℝ))
  have ha : a ≤ 1 := (div_le_one (by positivity : 0 < 2*(p:ℝ))).mpr (by linarith)
  have ha' : 0 ≤ a := by unfold a;positivity
  have hb : (30*C)^a ≤ 30*C := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 30*C by linarith) ha
  have hu : (C*allowance n/(ε/2))^a ≤ 30*C*((n:ℝ)/ε)^a := by
    have hL : C*allowance n/(ε/2) ≤ 30*C*((n:ℝ)/ε) := by
      rw [div_div_eq_mul_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left (allowance_le hn) hc'.le]) he.le
    have h₀ := allowance_pos n
    refine (Real.rpow_le_rpow (by positivity) hL ha').trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  unfold Fock.shape
  calc
    _ ≤ (5:ℝ)^(2*p) * (30*C*((n:ℝ)/ε)^a) * t^(1+a) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
        (by positivity)
    _ = _ := by unfold a;ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
