/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Variance
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial isolation on every strict prefix, with a moving endpoint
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

/-- One size condition independent of how close the prefix runs to time one. -/
def Prepared (n : ℕ) := Ready n (1/10000)

/-- Lower bound selected to allow the endpoint distance to shrink with n. -/
def clearance (n : ℕ) (δ : ℝ) := δ/(8*(n:ℝ)^3)

/-- The inverse of the available gap. -/
def invGap (n : ℕ) (δ : ℝ) := 8*(n:ℝ)^3/δ

/-- The open-interval comparison requires at least ten thousand spins. -/
theorem Prepared.large (hr : Prepared n) : 10000 ≤ n := hr.1

/-- The real size parameter in the finite estimates is strictly positive. -/
theorem Prepared.positive (hr : Prepared n) : 0 < (n:ℝ) := by
  have h := hr.large
  exact_mod_cast (show 0 < n by omega)

/-- Positivity and the exact reciprocal formula. -/
theorem clear_pos (hr : Prepared n) (hd : 0 < δ) :
    0 < clearance n δ ∧ (clearance n δ)⁻¹ = invGap n δ := by
  have hn := hr.positive
  exact ⟨by unfold clearance; positivity,inv_div _ _⟩

/-- Early matched comparison and late unimodality together avoid any
dependence of the size threshold on the prefix length. -/
theorem moving_gap (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) (1-δ)) :
    clearance n δ ≤ lowTwoGapD (well n s) (well_self n s) := by
  have hn := hr.large
  have hp := hr.positive
  have ht : (10000:ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total s (9999/10000) with h|h
  · refine le_trans ?_ (well_gap (by norm_num) (show Ready n (1/10000) from hr)
      ⟨hs.1,by linarith only [h]⟩)
    apply le_trans (b := 1)
    · rw [clearance,div_le_iff₀ (by positivity)]
      have he := pow_le_pow_left₀ (by norm_num) ht 3
      linarith only [he,hδ.2]
    · nlinarith only [pow_le_pow_left₀ (by norm_num) ht 2]
  have hg := gap_late hn ⟨h,by linarith [hs.2,hδ.1]⟩
  have hm : 4*((n:ℝ)+1)*n^2 ≤ 8*(n:ℝ)^3 := by
    linarith only [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith) (sq_nonneg (n:ℝ))]
  rw [clearance,div_le_iff₀ (by positivity),mul_comm]
  exact (show δ ≤ 1-s by linarith [hs.2]).trans
    (hg.trans (mul_le_mul_of_nonneg_right hm (lowTwoGapD_nonneg _ _)))

/-- Affine auxiliary path with an explicit lower bound on the spectral gap. -/
def longRun (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1) : Data (Sector n) where
  A := lift (spinH0 n)
  B := (1-δ) • velocity n
  g := clearance n δ
  self := by
    intro t
    rw [smul_smul,mul_comm t,← aux_eq]
    exact lift_self (well_self _ _)
  isolated := by
    intro t ht
    rw [smul_smul,mul_comm t,← aux_eq]
    have hn := hr.large
    exact isolate (well_self n _) (by rw [Fintype.card_fin];omega)
      (clear_pos hr hδ.1).1 (moving_gap hr hδ (prefix_time hδ ht))

/-- The auxiliary evolution agrees with the affine operator on
the exact rescaled parameter. -/
theorem longRun_eq (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    (longRun hr hδ).H s = aux n ((1-δ)*s) := by
  rw [Data.H,longRun,aux_eq]
  dsimp only
  rw [smul_smul,mul_comm s]

/-- The initial projection fixes the uniform superposition in
normalized layer coordinates. -/
theorem longRun_start (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    (longRun hr hδ).P 0 (QuantumSpike.initial n) = QuantumSpike.initial n := by
  have hn := hr.large
  have hd : 0 < (Nat.choose (n-1) 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1)
  have he : (longRun hr hδ).H 0 = lift ((Nat.choose (n-1) 2:ℝ) • unitDriver n) := by
    rw [longRun_eq]
    simp [aux,well,spinH0]
  have hi := (longRun hr hδ).isolated 0 (left_mem_Icc.mpr zero_le_one)
  apply (hi.fixes_iff _).mpr
  change (longRun hr hδ).H 0 _ = groundEnergy ((longRun hr hδ).H 0) • _
  rw [he,QuantumSpike.driver_zero _ hd,lift_scale,_root_.smul_apply,QuantumSpike.initial_zero,
    smul_zero,zero_smul]

/-- Prefix velocity in the original energy units. -/
theorem longRun_velocity (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ‖(longRun hr hδ).B‖ ≤ 7*(n:ℝ)^3 := by
  have := hr.large
  change ‖(1-δ) • velocity n‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hδ.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hδ.1.le)).trans
    (velocity_bound (by omega))

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
