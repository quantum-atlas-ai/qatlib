/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RandDepth24.MainResults.ConjugationBias
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Choosing a logarithmic interpolation order

The weight factor in the deterministic bias for [RandDepth24] is
logarithmic in the order, and can be absorbed into a geometric bound.
This gives an explicit logarithmic sufficient order at fixed
evolution generators. The integer-depth bound used with this order
is the bound of the conditioned design proved here.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.CommutLCHS26.MainResults.ChebyshevNodes
open scoped BigOperators

namespace Qatlib.Papers.RandDepth24.MainResults

private theorem decay_with_linear_weight {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (m : ℕ) :
    ((m : ℝ) + 1) * (u*u)^m ≤ (1 - u)⁻¹ * u^m := by
  have hsum : ((m : ℝ) + 1) * u^m ≤ (1 - u)⁻¹ := by
    calc
      _ = ∑ _i ∈ Finset.range (m + 1), u^m := by simp [nsmul_eq_mul, Nat.cast_succ]
      _ ≤ ∑ i ∈ Finset.range (m + 1), u^i := by
        exact Finset.sum_le_sum (fun i hi =>
          pow_le_pow_of_le_one hu.le hu1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      _ ≤ _ := by
        rw [← tsum_geometric_of_lt_one hu.le hu1]
        exact (summable_geometric_of_lt_one hu.le hu1).sum_le_tsum _
          (fun i _ => pow_nonneg hu.le i)
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsum (pow_nonneg hu.le _)

/-- A finite logarithmic sufficient order makes the Taylor remainder
with logarithmic Richardson weight mass smaller than the requested
error. The dependence on the fixed geometric rate is explicit. -/
theorem geometric_log_order (C q ε : ℝ) (hC : 0 < C) (hq : 0 < q) (hq1 : q < 1) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ 2 + max 0 (Real.log (C / ((1 - Real.sqrt q) * ε)) / (-Real.log (Real.sqrt q))) ∧
      C * q^m * Real.log ((m : ℝ) + 1) ≤ ε := by
  let u := Real.sqrt q
  have hu : 0 < u := Real.sqrt_pos.mpr hq
  have hu1 : u < 1 := by simpa only [u, Real.sqrt_one] using Real.sqrt_lt_sqrt hq.le hq1
  have hqu : q = u * u := by rw [← sq, Real.sq_sqrt hq.le]
  let Q := C / ((1 - u) * ε)
  let K := Real.log Q / (-Real.log u)
  have hneg : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu hu1)
  let T := C * (1 - u)⁻¹
  have hT : 0 < T := mul_pos hC (inv_pos.mpr (sub_pos.mpr hu1))
  have hQ : Q = T / ε := by
    simp only [Q, T, div_eq_mul_inv, mul_inv, mul_assoc]
  let m := ⌈max 0 K⌉₊ + 1
  have hKm : K ≤ (m : ℝ) := by
    have hceil := Nat.le_ceil (max 0 K)
    have hk := (le_max_right (0 : ℝ) K).trans hceil
    simpa only [m, Nat.cast_succ] using hk.trans (le_add_of_nonneg_right zero_le_one)
  have hlog : Real.log Q ≤ (m : ℝ) * (-Real.log u) := (div_le_iff₀ hneg).mp hKm
  have hpow : u^m ≤ ε / T := by
    apply (Real.log_le_log_iff (pow_pos hu _) (div_pos hε hT)).mp
    rw [Real.log_pow, Real.log_div hε.ne' hT.ne']
    rw [hQ, Real.log_div hT.ne' hε.ne'] at hlog
    linarith only [hlog]
  have hmpos : 0 < m := Nat.succ_pos _
  refine ⟨m, hmpos, ?_, ?_⟩
  · have hceil := Nat.ceil_lt_add_one (le_max_left (0 : ℝ) K)
    change (m : ℝ) ≤ 2 + max 0 K
    have hcast : (m : ℝ) = (⌈max 0 K⌉₊ : ℝ) + 1 := by simp [m]
    rw [hcast]
    linarith only [hceil]
  · have hlogm : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) + 1 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc
      _ ≤ C * q^m * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlogm (mul_nonneg hC.le (pow_nonneg hq.le _))
      _ = C * (((m : ℝ) + 1) * (u*u)^m) := by rw [← hqu]; ring
      _ ≤ C * ((1 - u)⁻¹ * u^m) :=
        mul_le_mul_of_nonneg_left (decay_with_linear_weight hu hu1 m) hC.le
      _ = T * u^m := by simp only [T, mul_assoc]
      _ ≤ T * (ε / T) := mul_le_mul_of_nonneg_left hpow hT.le
      _ = ε := by field_simp [hT.ne']

/-- At fixed evolution generators and normalized weights, the actual
mean qDRIFT conjugations achieve any deterministic tolerance using
logarithmic order and quartic depth in that order. -/
theorem qflo_deterministic_depth {A J : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A] [Fintype J]
    (p : J → ℝ) (H : J → A) (hp : ∑ j, p j = 1) :
    ∃ scale : ℕ, 0 < scale ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε > 0, ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ 2 + max 0 (Real.log (a / ε) / b) ∧
      (∀ i : Fin m, 0 < conditionedDepth scale m i ∧
        conditionedDepth scale m i ≤ scale * (16 * m^2 + 1)^2) ∧
      ‖(∑ i : Fin m, (weight m i : ℂ) •
          (qdriftConjugationStep p H ((conditionedDepth scale m i : ℂ)⁻¹)) ^ conditionedDepth scale m i)
        - generatedConjugation (∑ j, (p j : ℂ) • H j)‖ ≤ ε := by
  obtain ⟨scale, hscale, q, hq, C, hC, hbound⟩ := qdrift_conjugation_bias p H hp
  let L := 2 + 2 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  have hroot : Real.sqrt q < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq.1.le hq.2
  have hdenom : 0 < 1 - Real.sqrt q := sub_pos.mpr hroot
  refine ⟨scale, hscale, C * L / (1 - Real.sqrt q), -Real.log (Real.sqrt q), by positivity,
    neg_pos.mpr (Real.log_neg (Real.sqrt_pos.mpr hq.1) hroot), ?_⟩
  intro ε hε
  obtain ⟨m, hm, hmBound, herr⟩ := geometric_log_order (C * L) q ε (mul_pos hC hL) hq.1 hq.2 hε
  refine ⟨m, hm, ?_, fun i => ⟨conditioned_depth_pos scale m hscale hm i,
    conditioned_depth_bound scale m hm i⟩, ?_⟩
  · simpa only [div_div] using hmBound
  · refine (hbound m hm).trans ?_
    change C * q^m * (L * Real.log ((m : ℝ) + 1)) ≤ ε
    calc
      _ = (C * L) * q^m * Real.log ((m : ℝ) + 1) := by ring
      _ ≤ ε := herr

end Qatlib.Papers.RandDepth24.MainResults
