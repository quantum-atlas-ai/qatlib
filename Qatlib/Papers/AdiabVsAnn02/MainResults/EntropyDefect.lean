/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BinomialPeak
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The logarithmic error in the multiplicity approximation

A uniform logarithmic bound suffices to repair the absolute free energies
in Eqs. (30) and (39) of arXiv:quant-ph/0201031v1. At the middle layer we
also prove a divergent lower bound, without a Stirling approximation.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Multiplicity

open Real Filter

variable {n w : ℕ}

/-- The entropy approximation minus the exact logarithmic multiplicity. -/
def defect (n w : ℕ) : ℝ :=
  (n:ℝ) * binEntropy ((w:ℝ)/n) - log (Nat.choose n w)

private theorem interior (hw : 0 < w) (hu : w < n) :
    defect n w = log ((n:ℝ)^n) - log (scaled n w w) := by
  have hn : 0 < n := hw.trans hu
  have hp : 0 < (n:ℝ)-w := sub_pos.mpr (by exact_mod_cast hu)
  have hc := Nat.choose_pos hu.le
  have he : 1-(w:ℝ)/n = ((n:ℝ)-w)/n := by field_simp
  rw [defect,scaled,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_sub hu.le]
  rw [show binEntropy ((w:ℝ)/n) = -entropyTerm ((w:ℝ)/n) by rw [entropyTerm_eq_neg_binEntropy,neg_neg]]
  unfold entropyTerm
  rw [he,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  field_simp
  ring

/-- The loss in replacing the exact layer multiplicity by its entropy
estimate is between zero and log(n+1), including both endpoints. -/
theorem defect_bounds (hw : w ≤ n) :
    defect n w ∈ Set.Icc (0:ℝ) (log ((n:ℝ)+1)) := by
  have hl : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  rcases Nat.eq_zero_or_pos w with rfl|h
  · simpa [defect] using hl
  rcases hw.eq_or_lt with he|hu
  · subst n
    have hx : (w:ℝ) ≠ 0 := by positivity
    simpa [defect,div_self hx] using hl
  have hn : 0 < n := h.trans hu
  have hm : 0 < scaled n w w := by
    have hp : 0 < (n:ℝ)-w := sub_pos.mpr (by exact_mod_cast hu)
    have hc := Nat.choose_pos hw
    unfold scaled
    positivity
  have h₁ := log_le_log hm (scaled_bounds hu).1
  have h₂ := log_le_log (by positivity) (scaled_bounds hu).2
  rw [log_mul (by positivity) hm.ne'] at h₂
  rw [interior h hu]
  exact ⟨sub_nonneg.mpr h₁,sub_le_iff_le_add.mpr h₂⟩

/-- A squared central-binomial estimate obtained directly from the
two successive middle layers. -/
theorem central_square (m : ℕ) :
    ((m:ℝ)+1) * (Nat.centralBinom m:ℝ)^2 ≤ ((4:ℝ)^m)^2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hc := congrArg (fun k : ℕ => (k:ℝ)) (Nat.succ_mul_centralBinom_succ m)
    push_cast at hc
    have hp : ((m:ℝ)+2) * (2*(2*(m:ℝ)+1))^2 ≤ 16*((m:ℝ)+1)^3 := by
      linarith [show 0 ≤ (m:ℝ) from Nat.cast_nonneg m]
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((m:ℝ)+1)^2)
    calc
      _ = ((m:ℝ)+2) * (((m:ℝ)+1) * (Nat.centralBinom (m+1):ℝ))^2 := by ring
      _ = ((m:ℝ)+2) * (2*(2*(m:ℝ)+1))^2 * (Nat.centralBinom m:ℝ)^2 := by rw [hc]; ring
      _ ≤ 16*((m:ℝ)+1)^3 * (Nat.centralBinom m:ℝ)^2 :=
        mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = 16*((m:ℝ)+1)^2 * (((m:ℝ)+1) * (Nat.centralBinom m:ℝ)^2) := by ring
      _ ≤ 16*((m:ℝ)+1)^2 * ((4:ℝ)^m)^2 := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- Along even lengths the central error is at least half a logarithm. -/
theorem middle {m : ℕ} (hm : 0 < m) :
    log ((m:ℝ)+1) / 2 ≤ defect (2*m) m := by
  have hp := Nat.centralBinom_pos m
  have h := log_le_log (by positivity) (central_square m)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.centralBinom_eq_two_mul_choose] at h
  have hx : (m:ℝ) / ((2*m:ℕ):ℝ) = 2⁻¹ := by push_cast; field_simp
  rw [defect,hx,binEntropy_two_inv,Nat.cast_mul]
  push_cast at h ⊢
  linarith

/-- A single sequence of physical layers rules out a bounded remainder. -/
theorem middle_diverges : Tendsto (fun m => defect (2*m) m) atTop atTop := by
  have hn : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop 1] with m hm using middle hm)
    ((tendsto_log_atTop.comp hn).atTop_div_const (by norm_num : (0:ℝ) < 2))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Multiplicity
