/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.PairRows
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Selection of the equal-amplitude branch by the last nonzero coupling
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

variable {v : Sector n}

/-- Exact equation for the antisymmetric coordinate in the minimizing pair. -/
theorem imbalance_eq (hn : 10000 ≤ n) (he : aux n s v = groundEnergy (aux n s) • v) :
    (tied n s-groundEnergy (aux n s)+(1-s)*joint n) • (v (Fin.last n)-v (penult n)) =
      -(((1-s)*feed n) • v (bridge n)) := by
  have h₁ := last_row hn s v
  have h₂ := penult_row hn s v
  rw [he,PiLp.smul_apply] at h₁ h₂
  calc
    _ = (tied n s • v (Fin.last n)-((1-s)*joint n) • v (penult n)) -
        (tied n s • v (penult n)-((1-s)*joint n) • v (Fin.last n) -
          ((1-s)*feed n) • v (bridge n)) -
        groundEnergy (aux n s) • (v (Fin.last n)-v (penult n)) -
        ((1-s)*feed n) • v (bridge n) := by module
    _ = _ := by rw [← h₁,← h₂]; module

/-- Positivity of the field and the variational upper bound remove the small
factor 1−s. No division by the terminal spectral gap is needed. -/
theorem imbalance (hn : 10000 ≤ n) (hs : s < 1)
    (he : aux n s v = groundEnergy (aux n s) • v) :
    joint n*‖v (Fin.last n)-v (penult n)‖ ≤ feed n*‖v (bridge n)‖ := by
  have hx := sub_pos.mpr hs
  have hj : 0 ≤ joint n := by linarith only [(joint_bounds hn).1]
  have hf := (joint_bounds hn).2.2.1
  have ha := sub_nonneg.mpr (energy_tied hn s)
  have heq := congrArg norm (imbalance_eq hn he)
  rw [norm_smul,norm_neg,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg ha (mul_nonneg hx.le hj)),
    abs_of_nonneg (mul_nonneg hx.le hf)] at heq
  apply le_of_mul_le_mul_left _ hx
  linarith only [heq,mul_nonneg ha (norm_nonneg (v (Fin.last n)-v (penult n)))]

/-- Explicit bound on the *complex amplitudes*, including their relative phase. -/
theorem balance (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1)
    (he : aux n s v = groundEnergy (aux n s) • v) :
    ‖v (Fin.last n)-v (penult n)‖ ≤ 16*(n:ℝ)^6*(1-s)*‖v‖ := by
  have ht := sub_nonneg.mpr hs.2.le
  have hb : ¬paired n (bridge n).val := by simp only [paired,bridge];omega
  have hh := off_ground hn hs he (bridge n) hb
  have hu := mul_le_mul (joint_bounds hn).2.2.2 hh (norm_nonneg _) (by positivity)
  linarith only [imbalance hn hs.2 he,hu,
    mul_le_mul_of_nonneg_right (joint_bounds hn).1
      (norm_nonneg (v (Fin.last n)-v (penult n)))]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
