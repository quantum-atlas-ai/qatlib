/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Reference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The single-corner perturbation and its constant-delay scale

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


namespace Crossing

/-- The size shift is exactly n+1 and is supported only on the all-ones label. -/
theorem difference (x : Reg n) :
    perturbedPot x - weightPot x =
    if x = allOnes n then -((n:ℝ)+1) else 0 := by
  by_cases hx : x = allOnes n
  · subst x
    simp [weightPot, boolWeight_allOnes]
    ring
  simp [perturbedPot_of_ne hx, hx]

/-- At this input both the old and the new endpoint energies are exact. -/
theorem endpoints [NeZero n] :
    perturbedPot (ZeroStr n) = 0 ∧ perturbedPot (allOnes n) = -1 := by
  have h : ZeroStr n ≠ allOnes n := fun he => by
    have hv := congrFun he (0 : Fin n)
    simp [ZeroStr, allOnes] at hv
  exact ⟨by simp [perturbedPot_of_ne h, weightPot, boolWeight, ZeroStr],
    perturbedPot_allOnes _⟩

/-- The square root of the error mass is precisely the amplitude times n+1. -/
theorem corner_mass (n : ℕ) (hs : s ∈ Icc (0:ℝ) 1) :
    Real.sqrt (mass (perturbedPot (n := n)) s) = (n+1:ℝ) * amp1 s ^ n := by
  have he : trialVector n s (allOnes n) = amp1 s ^ n := by
    apply Complex.ofReal_injective
    rw [coordinate, (Hamming.corner n hs).1, Complex.ofReal_pow]
  unfold mass
  rw [Finset.sum_eq_single (allOnes n)]
  · rw [he, difference, ite_eq_left rfl, neg_mul, neg_sq, Real.sqrt_sq]
    exact mul_nonneg (by positivity) (pow_nonneg (amp1_nonneg hs.2) _)
  · intro i _ hi
    simp [difference, hi]
  · simp

/-- A true interior point has a gap bounded by twice the rank-one residual.
This strengthens the spectral estimate on page 9. -/
theorem critical [NeZero n] :
    ∃ s ∈ Ioo (0:ℝ) 1,
      minimumGap (perturbedPot (n := n)) ≤ Levels.separation (hermitian (perturbedPot (n := n)) s) ∧
      Levels.separation (hermitian (perturbedPot (n := n)) s) ≤
        2 * s * (n+1:ℝ) * (1 / Real.sqrt 2)^n := by
  obtain ⟨h0,h1⟩ := endpoints (n := n)
  obtain ⟨s,hs,_,hm,hg⟩ := boundary h0 (by rw [h0, h1]; norm_num :
    perturbedPot (allOnes n) < perturbedPot (ZeroStr n))
  refine ⟨s,hs,hm,hg.trans ?_⟩
  rw [corner_mass _ (Ioo_subset_Icc_self hs), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (ground_amplitude_bound hs.1.le hs.2.le n)
    (by have := hs.1; positivity)

/-- The bound has the same n-dependence as the displayed estimate at the minimum. -/
theorem minimum_bound (n : ℕ) [NeZero n] :
    minimumGap (perturbedPot (n := n)) ≤ 2 * (n+1:ℝ) * (1 / Real.sqrt 2)^n := by
  obtain ⟨s,hs,hm,hg⟩ := critical (n := n)
  refine hm.trans (hg.trans ?_)
  gcongr
  linarith [hs.2]

/-- Page 9 as a consequence of the stated inverse-squared-gap rule. This is
a bound under that criterion, without any converse adiabatic theorem. -/
theorem delay (n : ℕ) [NeZero n] {T : ℝ} (ht : 0 ≤ T)
    (h : 1 ≤ T * minimumGap (perturbedPot (n := n))^2) :
    (2:ℝ)^n / (4 * (n+1:ℝ)^2) ≤ T := by
  have e := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nonneg _) (minimum_bound n) 2) ht)
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at e
  apply (div_le_iff₀ (by positivity : 0 < 4 * (n+1:ℝ)^2)).mpr
  rw [div_pow, one_pow] at e
  field_simp at e
  linarith

end Crossing

end Qatlib.Papers.AdiabPower02.MainResults.Physical
