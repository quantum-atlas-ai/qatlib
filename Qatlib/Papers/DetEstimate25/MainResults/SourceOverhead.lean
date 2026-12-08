/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DetEstimate25.MainResults.StepCount.SourceMainComplexity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Absorbing the inverse Fourier transform in the determinant bound

Appendix B of [arXiv:2504.11049v2](https://arxiv.org/abs/2504.11049v2)
accounts for the inverse Fourier transform separately from controlled simulation.
The following bounds absorb that term under the same sparse-oracle interface,
and allow integer trial counts and binary phase registers rounded up once.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.DetEstimate25.MainResults.StepCount

namespace Qatlib.Papers.DetEstimate25.MainResults

/-- The squared size of an integer pointer register is bounded by twice the
number of its binary basis states. -/
private theorem pointer_square_le (m : ℕ) : (m : ℝ)^2 ≤ 2*(2:ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : 3 ≤ m
    · have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
      have hp := mul_nonneg (show 0 ≤ (m:ℝ)-3 by linarith) (Nat.cast_nonneg (α:=ℝ) m)
      rw [Nat.cast_succ, pow_succ (2:ℝ) m]
      nlinarith only [ih, hp, hm']
    · have ht : m ≤ 2 := by omega
      interval_cases m <;> norm_num

/-- Appendix B's approximate inverse Fourier transform cost is dominated by
the number of controlled evolution calls. -/
theorem pointer_transform_le (m : ℕ) :
    (m:ℝ)*Real.log (m:ℝ) ≤ 2*(2:ℝ)^m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  have hl : Real.log (m:ℝ) ≤ (m:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hm)
    linarith
  have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m)
  rw [← pow_two] at h
  exact h.trans (pointer_square_le m)

/-- The logarithmic factor in the source sparse simulation estimate has a
uniform positive lower bound in the large-size small-error regime. -/
private theorem sparse_factor_lower {s n ε : ℝ}
    (hs : 1 ≤ s) (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/2) :
    (Real.log 2)^3 ≤ s^2 * Real.log n * (Real.log (s^2/ε))^2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs2 : 1 ≤ s^2 := by nlinarith [sq_nonneg (s-1)]
  have hln := Real.log_le_log (by norm_num : (0:ℝ)<2) hn
  have hsr : 2 ≤ s^2/ε := (le_div_iff₀ he).mpr (by linarith)
  have hls := Real.log_le_log (by norm_num : (0:ℝ)<2) hsr
  have hpow := pow_le_pow_left₀ hlog2.le hls 2
  calc
    _ = 1 * Real.log 2 * (Real.log 2)^2 := by ring
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul hs2 hln hlog2.le (by linarith)) hpow (by positivity)
        (mul_nonneg (sq_nonneg _) (hlog2.le.trans hln))

/-- Appendix B's total time with the Fourier overhead and rounded trial and
phase sizes. The constant of the external sparse-simulation bound is carried
through unchanged as a multiplier of the paper's Eq. (1). -/
theorem source_determinant_time_bound
    (κ s ε n Δ μ simulateTime simulationConstant fourierConstant totalTime : ℝ)
    (trials m : ℕ)
    (hκ : 1 ≤ κ) (hs : 1 ≤ s) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hn : 2 ≤ n) (hΔ : 0 ≤ Δ) (hμ : Real.log 2 ≤ μ)
    (hΔle : Δ ≤ Real.log κ / 2)
    (hSim : 0 ≤ simulationConstant) (hF : 0 ≤ fourierConstant)
    (hOracle : simulateTime ≤ simulationConstant *
      (s^2*Real.log n*(Real.log (s^2/ε))^2))
    (hTrials : (trials:ℝ) ≤ 2*(2*Δ/(μ*ε))^2)
    (hPointer : (2:ℝ)^m ≤ 4*(4*κ/(μ*ε)))
    (hTime : totalTime ≤ (trials:ℝ) *
      ((2:ℝ)^m * simulateTime + fourierConstant*((m:ℝ)*Real.log (m:ℝ)))) :
    totalTime ≤
      (32/(Real.log 2)^3) * (simulationConstant+2*fourierConstant/(Real.log 2)^3) *
        (κ * (Real.log κ)^2 * s^2 / ε^3 * Real.log n * (Real.log (s^2/ε))^2) := by
  let base := s^2*Real.log n*(Real.log (s^2/ε))^2
  let c := simulationConstant+2*fourierConstant/(Real.log 2)^3
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hμp : 0 < μ := hlog.trans_le hμ
  have hb0 : 0 ≤ base := (pow_nonneg hlog.le 3).trans (sparse_factor_lower hs hn he he')
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hFScale : 2*fourierConstant ≤ (2*fourierConstant/(Real.log 2)^3)*base := by
    have h := mul_le_mul_of_nonneg_left (sparse_factor_lower hs hn he he')
      (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hF) (pow_nonneg hlog.le 3))
    convert h using 1
    field_simp
  have hOne :
      (2:ℝ)^m * simulateTime + fourierConstant*((m:ℝ)*Real.log (m:ℝ))
        ≤ (2:ℝ)^m*(c*base) := by
    have hL := mul_le_mul_of_nonneg_left hOracle (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m)
    have hR := mul_le_mul_of_nonneg_left (pointer_transform_le m) hF
    have h' := mul_le_mul_of_nonneg_left hFScale (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m)
    dsimp [c]
    dsimp [base] at hL h' ⊢
    nlinarith only [hL, hR, h']
  have hPair : (trials:ℝ)*(2:ℝ)^m ≤ 2*(2*Δ/(μ*ε))^2 * (4*(4*κ/(μ*ε))) :=
    mul_le_mul hTrials hPointer (by positivity) (by positivity)
  have hMain := step_count_product_bound κ s ε n Δ μ base hκ he
    ((by norm_num : (1:ℝ) ≤ 2).trans hn) hΔ hμ hΔle hb0 le_rfl
  calc
    totalTime ≤ (trials:ℝ) * ((2:ℝ)^m * simulateTime + fourierConstant*((m:ℝ)*Real.log (m:ℝ))) := hTime
    _ ≤ (trials:ℝ) * ((2:ℝ)^m * (c*base)) := mul_le_mul_of_nonneg_left hOne (Nat.cast_nonneg _)
    _ = ((trials:ℝ)*(2:ℝ)^m)*(c*base) := by ring
    _ ≤ (2*(2*Δ/(μ*ε))^2 * (4*(4*κ/(μ*ε))))*(c*base) :=
      mul_le_mul_of_nonneg_right hPair (mul_nonneg hc hb0)
    _ = 8*c*((2*Δ/(μ*ε))^2*(4*κ/(μ*ε))*base) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hMain (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hc)
      convert h using 1
      dsimp [c]
      ring

/-- Rounding the logarithm of a positive real target to the next pointer size
gives a binary grid between the target and twice that target. -/
private theorem binary_grid_window (a : ℝ) (ha : 1 ≤ a) :
    let m := ⌈Real.log a/Real.log 2⌉₊
    a ≤ (2:ℝ)^m ∧ (2:ℝ)^m ≤ 2*a := by
  dsimp only
  let r := Real.log a/Real.log 2
  let m := ⌈r⌉₊
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 ≤ r := div_nonneg (Real.log_nonneg ha) hlog2.le
  have hpow : (2:ℝ)^r = a := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp [r]
    have hcancel : Real.log 2 * (Real.log a/Real.log 2) = Real.log a := by
      field_simp [hlog2.ne']
    rw [hcancel, Real.exp_log ha0]
  constructor
  · change a ≤ (2:ℝ)^m
    calc
      _ = (2:ℝ)^r := hpow.symm
      _ ≤ (2:ℝ)^(m:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil r)
      _ = _ := Real.rpow_natCast _ _
  · calc
      (2:ℝ)^m = (2:ℝ)^(m:ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2:ℝ)^(r+1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hr).le
      _ = 2*a := by rw [Real.rpow_add (by norm_num), Real.rpow_one, hpow, mul_comm]

/-- Appendix C's parameter choice survives rounding to a positive number of
shots and a binary phase grid. The returned relative bound is the Appendix C
error budget, conditional on its pointwise phase-noise model. -/
theorem source_rounded_precision {κ μ ε Δ : ℝ}
    (hκ : 1 ≤ κ) (hμ : 0 < μ) (he : 0 < ε) (hΔ : 0 ≤ Δ)
    (hsmall : μ*ε ≤ 2) (hTrials : 1 ≤ (2*Δ/(μ*ε))^2) :
    ∃ trials m : ℕ, 0 < trials ∧
      (trials:ℝ) ≤ 2*(2*Δ/(μ*ε))^2 ∧
      (2:ℝ)^m ≤ 4*(4*κ/(μ*ε)) ∧
      2*κ < (2:ℝ)^m ∧
      (1/μ) * (2*κ/((2:ℝ)^m-2*κ) + Δ/Real.sqrt (trials:ℝ)) ≤ ε := by
  let mc := (2*Δ/(μ*ε))^2
  let base := 4*κ/(μ*ε)
  let q := base+2*κ
  let trials := ⌈mc⌉₊
  let m := ⌈Real.log q/Real.log 2⌉₊
  have hμε : 0 < μ*ε := mul_pos hμ he
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hbase : 0 < base := div_pos (by positivity) hμε
  have hq : 1 ≤ q := by dsimp only [q]; linarith
  have hT : mc ≤ (trials:ℝ) := Nat.le_ceil _
  have hTpos : 0 < (trials:ℝ) := (zero_lt_one.trans_le hTrials).trans_le hT
  obtain ⟨hqlo,hqhi⟩ := binary_grid_window q hq
  have hA : 2*κ ≤ base := by
    dsimp only [base]
    apply (le_div_iff₀ hμε).mpr
    have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2*κ by positivity)
    nlinarith only [h]
  have hgap : 0 < (2:ℝ)^m-2*κ := by
    change q ≤ (2:ℝ)^m at hqlo
    dsimp only [q] at hqlo
    linarith
  have hMC : Δ/Real.sqrt (trials:ℝ) ≤ μ*ε/2 := by
    have hs : 2*Δ/(μ*ε) ≤ Real.sqrt (trials:ℝ) :=
      (Real.le_sqrt (by positivity) hTpos.le).mpr hT
    have h := (div_le_iff₀ hμε).mp hs
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hTpos)).mpr
    nlinarith only [h]
  have hQPE : 2*κ/((2:ℝ)^m-2*κ) ≤ μ*ε/2 := by
    have hB : base ≤ (2:ℝ)^m-2*κ := by
      change q ≤ (2:ℝ)^m at hqlo
      dsimp only [q] at hqlo
      linarith
    have hb := (div_le_iff₀ hμε).mp hB
    apply (div_le_iff₀ hgap).mpr
    nlinarith only [hb]
  refine ⟨trials,m,by exact_mod_cast hTpos,?_,?_,sub_pos.mp hgap,?_⟩
  · have htr := Nat.ceil_lt_add_one (show 0 ≤ mc by positivity)
    change (trials:ℝ) ≤ 2*mc
    linarith only [htr, hTrials]
  · change (2:ℝ)^m ≤ 4*base
    change (2:ℝ)^m ≤ 2*q at hqhi
    dsimp only [q] at hqhi
    linarith only [hqhi,hA]
  · rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hμ).mpr
    nlinarith only [hQPE,hMC]

/-- The same rounded choices realize the source relative error budget and
Appendix B's time bound under the paper's phase-noise and oracle interfaces. -/
theorem source_rounded_determinant
    (κ s ε n Δ μ simulateTime simulationConstant fourierConstant : ℝ)
    (hκ : 1 ≤ κ) (hs : 1 ≤ s) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hn : 2 ≤ n) (hΔ : 0 ≤ Δ) (hμ : Real.log 2 ≤ μ) (hΔle : Δ ≤ Real.log κ/2)
    (hSmall : μ*ε ≤ 2) (hMin : 1 ≤ (2*Δ/(μ*ε))^2)
    (hSim : 0 ≤ simulationConstant) (hF : 0 ≤ fourierConstant)
    (hOracle : simulateTime ≤ simulationConstant * (s^2*Real.log n*(Real.log (s^2/ε))^2)) :
    ∃ trials m : ℕ, 0 < trials ∧ 2*κ < (2:ℝ)^m ∧
      (1/μ)*(2*κ/((2:ℝ)^m-2*κ) + Δ/Real.sqrt (trials:ℝ)) ≤ ε ∧
      (trials:ℝ)*((2:ℝ)^m*simulateTime + fourierConstant*((m:ℝ)*Real.log (m:ℝ))) ≤
        (32/(Real.log 2)^3) * (simulationConstant+2*fourierConstant/(Real.log 2)^3) *
          (κ * (Real.log κ)^2 * s^2 / ε^3 * Real.log n * (Real.log (s^2/ε))^2) := by
  have hμp : 0 < μ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hμ
  obtain ⟨trials,m,ht,htb,hmb,hgap,hbudget⟩ :=
    source_rounded_precision hκ hμp he hΔ hSmall hMin
  refine ⟨trials,m,ht,hgap,hbudget,?_⟩
  exact source_determinant_time_bound κ s ε n Δ μ simulateTime simulationConstant
    fourierConstant _ trials m hκ hs he he' hn hΔ hμ hΔle hSim hF hOracle htb hmb le_rfl

end Qatlib.Papers.DetEstimate25.MainResults
