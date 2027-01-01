/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TailMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential scale with all polynomial and instance quantifiers explicit

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Tail

open Real
open scoped Topology

/-- The cost bound printed for the instance class also controls the deviation. -/
theorem scale {k : ℕ} (h : 1 ≤ n) (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M * (n:ℝ)^k) :
    Controlled f ((M+1) * (n:ℝ)^(k+1)) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h
  intro x
  have hw : weightPot x ≤ n := by
    unfold weightPot
    have hx : boolWeight x ≤ n := by
      simpa [boolWeight] using Finset.card_le_univ (Finset.univ.filter fun i => x i = true)
    exact_mod_cast hx
  have hw' : 0 ≤ weightPot x := Nat.cast_nonneg _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hw', pow_succ, add_mul, one_mul, ← mul_assoc]
  exact add_le_add ((hf x).trans (le_mul_of_one_le_right (by positivity) hn))
    (hw.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)))

/-- A fixed polynomial prefactor can be absorbed uniformly into any positive rate. -/
theorem absorb (k : ℕ) (M : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, M * (n:ℝ)^k ≤ exp (n*a) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (exp_pos (-a)).le (exp_lt_one_iff.mpr (by linarith))).const_mul M
  filter_upwards [h.eventually (gt_mem_nhds (by simp : M * 0 < (1 : ℝ)))] with n hn
  change M*((n:ℝ)^k*exp (-a)^n) < (1:ℝ) at hn
  rw [← exp_nat_mul, mul_neg, exp_neg, ← mul_assoc, ← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _), one_mul] at hn
  exact hn.le

/-- Section 7.3 for all signed costs of the stated polynomial size. The threshold
does not depend on the path parameter, the instance, or its minimizing label. -/
theorem exponential (he : 0 < ε) (k : ℕ) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Reg n → ℝ, Agrees f ε →
      (∀ x, |f x| ≤ M * (n:ℝ)^k) → (∃ y, f y < 0) →
      (∀ s ∈ Icc (0:ℝ) 1,
        ‖(WithLp.toLp 2 ((costHamiltonian f - costHamiltonian weightPot) *ᵥ
           Hamming.vector n s) : EuclideanSpace ℂ (Reg n))‖ ≤ exp (-(n:ℝ)*(ε^2/2))) ∧
      Crossing.minimumGap f ≤ exp (-(n:ℝ)*(ε^2/2)) ∧
      ∀ T : ℝ, 0 ≤ T → 1 ≤ T * Crossing.minimumGap f ^ 2 → exp (n*ε^2) ≤ T := by
  filter_upwards [eventually_ge_atTop 1,
    absorb (k+1) (2*(M+1)) (by positivity : 0 < ε^2/2)] with n hn hl
  have _ : NeZero n := ⟨by omega⟩
  intro f ha hf hy
  obtain ⟨y,hy⟩ := hy
  have hc := scale hn hM hf
  have cap : 2*((M+1) * (n:ℝ)^(k+1) * exp (-(n:ℝ)*ε^2)) ≤ exp (-(n:ℝ)*(ε^2/2)) := by
    rw [← mul_assoc, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1
    ring
  have hg := (minimum ha hc he.le hy).trans cap
  refine ⟨?_, hg, ?_⟩
  · intro s hs
    rw [physical]
    exact (root_bound ha hc he.le hs).trans
      (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)) cap)
  intro T ht hT
  have h := hT.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Crossing.nonneg f) hg 2) ht)
  rw [sq (exp _), ← exp_add, show -(n:ℝ)*(ε^2/2) + -n*(ε^2/2) = -(n*ε^2) by ring,
    exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul] at h
  exact h

end Tail

end Qatlib.Papers.AdiabPower02.MainResults.Physical
