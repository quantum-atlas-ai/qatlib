/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectPulse
public import Qatlib.Papers.RepeatedLind23.MainResults.ExecutionCost

@[expose] public section

/-!
# A degree bound uniform in the physical data and pass count

Comparing a single term of the exponential series at four times the
total scaled duration with the full series supplies the factor needed
for local precision. No bound on the Hamiltonian masses is imposed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Execution

variable {m n : ℕ} {ε : ℝ}

/-- Local precision term for any positive number of passes. The denominator
comes from evaluating the exponential majorant at scale four times the count. -/
def precisionTerm (m n : ℕ) (ε : ℝ) :=
  (Real.log m + Real.log (1/ε)) / Real.log (4*n)

/-- Taylor order for one pulse of dimensionless duration `s`. -/
def orderFor (m n : ℕ) (ε s : ℝ) :=
  ⌈4*n*|s| + 2*precisionTerm m n ε + 12⌉₊

/-- The factor four ensures a positive denominator even in a one-pass schedule. -/
theorem log_scale (hn : 0 < n) : 1 ≤ Real.log (4*n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  refine le_trans (b := Real.log (2^2)) ?_ (Real.log_le_log (by norm_num) (by linarith))
  rw [Real.log_pow]
  norm_num at *
  linarith

/-- Nonnegativity of the precision cost for errors at most one. -/
theorem precisionTerm_nonneg (hm : 0 < m) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    0 ≤ precisionTerm m n ε :=
  div_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast hm))
    (Real.log_nonneg ((le_div_iff₀ he).2 (by linarith)))) (zero_le_one.trans (log_scale hn))

private theorem log_budget (m : ℕ) (hn : 0 < n) (s ε : ℝ) :
    4*n*|s| + Real.log 512 + 2*(Real.log m + Real.log n) + 2*Real.log (1/ε) ≤
      (orderFor m n ε s : ℝ) * Real.log (4*n) := by
  have hl := log_scale hn
  have hl' : 0 < Real.log (4*n) := zero_lt_one.trans_le hl
  have h₁ : Real.log n ≤ Real.log (4*n) :=
    Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h₂ : Real.log 512 ≤ 9 * Real.log (4*n) := by
    have h := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
      (show (2 : ℝ) ≤ 4*n by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    rw [show (512 : ℝ) = 2^9 by norm_num,Real.log_pow]
    norm_num
    linarith
  have h₃ := le_mul_of_one_le_right (show (0 : ℝ) ≤ 4*n*|s| by positivity) hl
  have h₄ : precisionTerm m n ε * Real.log (4*n) = Real.log m + Real.log (1/ε) :=
    div_mul_cancel₀ _ hl'.ne'
  have hd : 4*n*|s| + 2*precisionTerm m n ε + 12 ≤ (orderFor m n ε s : ℝ) := Nat.le_ceil _
  linarith only [mul_le_mul_of_nonneg_right hd hl'.le,h₁,h₂,h₃,h₄,hl]

private theorem power_budget (hm : 0 < m) (hn : 0 < n) (he : 0 < ε) (s : ℝ) :
    Real.exp (4*n*|s|) * 512 * ((m*n : ℕ) : ℝ)^2 * (1/ε)^2 ≤
      (4*(n : ℝ)) ^ (orderFor m n ε s) := by
  rw [Nat.cast_mul,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity)]
  push_cast
  exact log_budget m hn s ε

/-- The factorial tail is small enough for the full column tolerance, with
its dependence on both the number of baths and the number of passes. -/
theorem order_error (hm : 0 < m) (hn : 0 < n) (he : 0 < ε) (s : ℝ) :
    exponentialTaylorError s (orderFor m n ε s) ≤ (tolerance m n ε / 2)^2 / 4 := by
  let d := orderFor m n ε s
  have ht := Real.pow_div_factorial_le_exp _ (show 0 ≤ 4*n*|s| by positivity) d
  have hq : |s|^d / (d.factorial : ℝ) ≤ Real.exp (4*n*|s|) / (4*(n : ℝ))^d := by
    rw [le_div_iff₀ (by positivity),mul_comm,← mul_div_assoc,← mul_pow]
    exact ht
  refine (mul_le_mul_of_nonneg_right hq (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hx := power_budget hm hn he s
  unfold tolerance
  unfold d
  field_simp at hx ⊢
  linarith only [hx]

/-- A sufficient integer degree with explicit upper bound and no physical
scale, dimension or count hidden in the constant. -/
theorem order_bounds (hm : 0 < m) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : ℝ) :
    Sufficient s (tolerance m n ε / 2) (orderFor m n ε s) ∧
      (orderFor m n ε s : ℝ) ≤ 4*n*|s| + 2*precisionTerm m n ε + 13 := by
  have h := precisionTerm_nonneg hm hn he he'
  have h₁ := le_mul_of_one_le_left (abs_nonneg s) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have h₂ : 4*n*|s| + 2*precisionTerm m n ε + 12 ≤ (orderFor m n ε s : ℝ) := Nat.le_ceil _
  refine ⟨⟨?_,?_,order_error hm hn he s⟩,?_⟩
  · have ht : 0 < (orderFor m n ε s : ℝ) := lt_of_lt_of_le (by positivity) h₂
    exact_mod_cast ht
  · linarith [abs_nonneg s]
  · unfold orderFor
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 4*n*|s| + 2*precisionTerm m n ε + 12 by positivity)
    linarith

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
