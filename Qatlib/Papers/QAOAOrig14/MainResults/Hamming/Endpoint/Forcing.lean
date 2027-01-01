/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Removal of the scalar slope on the tied eigenspace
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

/-- First-order slope of the symmetric terminal combination. -/
def rate (n : ℕ) := baseCost n-fieldCost n+joint n

/-- Excitation source after subtracting a scalar multiple of the ground vector. -/
def forcing (n : ℕ) (v : Sector n) := velocity n v-rate n • v

/-- Full norm bound independent of the closing gap. -/
theorem forcing_bound (hn : 10000 ≤ n) (v : Sector n) :
    ‖forcing n v‖ ≤ 10*(n:ℝ)^3*‖v‖ := by
  obtain ⟨hd,hf,hb,hc⟩ := scales hn
  have hh : |rate n| ≤ 3*(n:ℝ)^3 := by
    unfold rate
    apply abs_le.mpr
    constructor <;> linarith only [hd,hf,hb,hc,(joint_bounds hn).1,
      (joint_bounds hn).2.1,show 0 ≤ (n:ℝ)^3 by positivity]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have ht := ((velocity n).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (velocity_bound (by omega : 4 ≤ n)) (norm_nonneg v))
  linarith only [ht,mul_le_mul_of_nonneg_right hh (norm_nonneg v)]

private theorem forcing_eq (hn : 10000 ≤ n) (v : Sector n) (i : Fin (n+1))
    (hi : paired n i.val) :
    forcing n v i = baseCost n • v i-aux n 0 v i-rate n • v i := by
  have ha : aux n 0 = lift (spinH0 n) := by rw [aux_eq]; module
  have hb : lift (rightCost n) v i = baseCost n • v i := by
    rw [rightCost,Trap.diagonal_apply,← paired_eq hn hi,site,← Complex.coe_smul]
    rfl
  rw [forcing,velocity,PiLp.sub_apply,PiLp.smul_apply,_root_.sub_apply,PiLp.sub_apply,hb,ha]

/-- Terminal forcing is determined by the antisymmetric amplitude. -/
theorem forcing_last (hn : 10000 ≤ n) (v : Sector n) :
    forcing n v (Fin.last n) = joint n • (v (penult n)-v (Fin.last n)) := by
  rw [forcing_eq hn v _ (Or.inl rfl),last_row hn,tied,rate]
  module

/-- The penultimate forcing sees just one additional layer. -/
theorem forcing_penult (hn : 10000 ≤ n) (v : Sector n) :
    forcing n v (penult n) = joint n • (v (Fin.last n)-v (penult n))+feed n • v (bridge n) := by
  rw [forcing_eq hn v _ (Or.inr rfl),penult_row hn,tied,rate]
  module

/-- Inside the pair the excitation source is itself small, compensating for
the potential divergence of the inverse on precisely these two sites. -/
theorem forcing_pair (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1) {v : Sector n}
    (he : aux n s v = groundEnergy (aux n s) • v)
    (i : Fin (n+1)) (hi : paired n i.val) :
    ‖forcing n v i‖ ≤ 16*(n:ℝ)^6*(1-s)*‖v‖ := by
  have ht := sub_nonneg.mpr hs.2.le
  have hb : ¬paired n (bridge n).val := by simp only [paired,bridge];omega
  have hh := off_ground hn hs he (bridge n) hb
  have hu := mul_le_mul (joint_bounds hn).2.2.2 hh (norm_nonneg _) (by positivity)
  have hj : 0 ≤ joint n := by linarith only [(joint_bounds hn).1]
  have hq := imbalance hn hs.2 he
  rcases hi with h|h
  · rw [show i=Fin.last n from Fin.ext h,forcing_last hn,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hj,norm_sub_rev]
    linarith only [hu,hq,mul_nonneg (joint_bounds hn).2.2.1 (norm_nonneg (v (bridge n)))]
  rw [show i=penult n from Fin.ext h,forcing_penult hn]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hj,
    abs_of_nonneg (joint_bounds hn).2.2.1]
  linarith only [hu,hq]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
