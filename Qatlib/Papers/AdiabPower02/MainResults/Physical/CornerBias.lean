/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Reciprocal
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.SpinLevels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The marked string in the independent-spin eigenbasis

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


namespace Early

open ProductState

/-- Law of the excitation bit when the marked corner is measured in the
product eigenbasis. -/
def bias (s : ℝ) (c : Bool) := spin s c true ^ 2 / scale s

/-- The law is nonnegative. -/
theorem nonneg (hs : 0 ≤ s) (c : Bool) : 0 ≤ bias s c :=
  div_nonneg (sq_nonneg _) (scale_pos hs).le

/-- Column normalization. -/
theorem unit (hs : 0 ≤ s) : bias s true + bias s false = 1 := by
  rw [bias,bias,← add_div]
  apply (div_eq_iff (scale_pos hs).ne').mpr
  simp [spin,scale]

/-- Formula without divisions for the probability of one excitation. -/
theorem tilt (hs : 0 ≤ s) : 2 * splitSize s * bias s true = splitSize s + s := by
  rw [bias,← mul_div_assoc,div_eq_iff (scale_pos hs).ne']
  simp only [spin,↓reduceIte,scale]
  linear_combination (splitSize s + s) * split_sq s

/-- The probability lies on the upper half of the probability interval. -/
theorem half (hs : 0 ≤ s) : 1/2 ≤ bias s true := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * splitSize s by have := split_pos s; positivity)
  rw [tilt hs]
  linarith

/-- On the first half of the path the marked defect remains below the
mean excitation energy by a fixed factor. -/
theorem subcritical (hs : s ∈ Icc (0:ℝ) (1/2)) :
    7*s ≤ 6 * (splitSize s * bias s true) := by
  have h := tilt hs.1
  have hp := split_pos s
  have hq : 4*s ≤ 3*splitSize s := by
    nlinarith [split_sq s,hs.1,hs.2,
      sq_nonneg (1-2*s),mul_nonneg (sub_nonneg.mpr hs.2) hs.1]
  linarith

/-- Each squared corner coordinate factors exactly into the normalized
law times the common column length. -/
theorem column (hs : 0 ≤ s) (x : Reg n) :
    wave s x (allOnes n)^2 = scale s ^ n * Tail.probability (bias s) x := by
  simp only [wave,allOnes,Tail.probability,bias,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow]
  exact (mul_div_cancel₀ _ (pow_ne_zero n (scale_pos hs).ne')).symm

/-- Uniform bound on the reduced inverse at the marked corner. -/
theorem corner_bound (hn : 100 ≤ n) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    s * ((n:ℝ)+1) * (∑ x : Reg n, wave s x (allOnes n)^2 / (weight x:ℝ)) ≤
      (15/16) * splitSize s * scale s ^ n := by
  have hi := inverse hn (nonneg hs.1) (unit hs.1) (half hs.1)
  have h0 : 0 ≤ mean (bias s) n (fun k => 1/k) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => nonneg hs.1 _) (by positivity)
  have he : (∑ x : Reg n, wave s x (allOnes n)^2 / (weight x:ℝ)) =
      scale s ^ n * mean (bias s) n (fun k => 1/k) := by
    rw [mean,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [column hs.1]; ring
  rw [he,← mul_assoc,mul_right_comm _ (scale s ^ n)]
  apply mul_le_mul_of_nonneg_right _ (pow_pos (scale_pos hs.1) n).le
  have hd := split_pos s
  have h1 := mul_le_mul_of_nonneg_right (subcritical hs)
    (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) h0)
  linarith [mul_le_mul_of_nonneg_left hi hd.le]

end Early

end Qatlib.Papers.AdiabPower02.MainResults.Physical
