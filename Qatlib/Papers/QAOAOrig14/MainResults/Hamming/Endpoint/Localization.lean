/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Prefix
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Localization with an explicit cost for the vanishing gap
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

variable {A F : Op n} {K : ℝ}

/-- The actual auxiliary energy has a uniform bound in norm. -/
theorem longRun_energy (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |groundEnergy ((longRun hr hδ).H s)| ≤ 6*(n:ℝ)^3 ∧
    |groundEnergy ((longRun hr hδ).H s)| ≤ (1-δ)*s*trial 3 n+1 := by
  have hn := hr.large
  have hu := prefix_mem hδ hs
  have hg := (ground_isLeast (lift_self (well_self n ((1-δ)*s)))).1
  have he := aux_range (by omega : 4 ≤ n) hu hg
  rw [longRun_eq,aux,abs_of_nonneg he.1]
  exact ⟨he.2,well_ground (show Ready n (1/10000) from hr) hu⟩

/-- Localization for a shifted auxiliary equation with a known source. -/
theorem longRun_shift (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (he : (longRun hr hδ).Z s*A = F)
    (ha : ‖A‖ ≤ K) (hf : Localized F K) : Localized A K := by
  let e := groundEnergy ((longRun hr hδ).H s)
  have hsc : (e:ℂ) • A = e • A := by
    ext v i
    exact Complex.coe_smul e (A v i)
  have hh : aux n ((1-δ)*s)*A = A*((e:ℂ) • (1 : Op n))+F := by
    rw [← longRun_eq hr hδ,mul_smul_comm,mul_one,← he,Data.Z,shifted,sub_mul,
      smul_mul_assoc,one_mul,hsc]
    exact (add_sub_cancel _ _).symm
  have hb : ‖(e:ℂ) • (1 : Op n)‖ ≤ (1-δ)*s*trial 3 n+1 := by
    rw [norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (longRun_energy hr hδ hs).2
  exact localize hr.large (prefix_mem hδ hs) hh hb ha hf

/-- Complete ground projection, uniformly exponentially localized
at every depth of the forbidden interval. -/
theorem longRun_local (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : Localized ((longRun hr hδ).P s) 1 :=
  longRun_shift hr hδ hs ((longRun hr hδ).isolated s hs).shift_proj
    ((longRun hr hδ).isolated s hs).proj_norm.le (local_zero zero_le_one)

/-- The reduced inverse may be large for a moving cutoff. -/
theorem longRun_norm (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : ‖(longRun hr hδ).R s‖ ≤ invGap n δ :=
  ((longRun hr hδ).isolated _ hs).reduced_le.trans_eq (clear_pos hr hδ.1).2

/-- A single inverse transports exponential localization while paying
only a polynomial cost when δ decays as a power of n. -/
theorem longRun_inverse (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hk : 0 ≤ K) (hf : Localized F K) :
    Localized ((longRun hr hδ).R s * F) (K+(1+invGap n δ)*‖F‖) := by
  let D := longRun hr hδ
  have he : D.Z s * (D.R s*F) = F-D.P s*F := by
    have h : D.Z s*D.R s = 1-D.P s := (D.isolated _ hs).shift_reduced
    rw [← mul_assoc,h,sub_mul,one_mul]
  have hd := hδ.1
  have hl : 0 ≤ invGap n δ := by unfold invGap; positivity
  refine longRun_shift hr hδ hs he ?_ ?_
  · have hm := (norm_mul_le ((longRun hr hδ).R s) F).trans
      (mul_le_mul_of_nonneg_right (longRun_norm hr hδ hs) (norm_nonneg F))
    linarith only [hm,hk,norm_nonneg F]
  · apply (hf.sub ((longRun_local hr hδ hs).right F)).mono
    linarith only [mul_nonneg hl (norm_nonneg F)]

/-- Exponentially small leakage on the full ground projection. -/
theorem longRun_leak (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ‖defect n ((1-δ)*s)*(longRun hr hδ).P s‖ ≤ leak n := by
  simpa only [mul_one] using
    (longRun_local hr hδ hs).leakage zero_le_one hr.large (prefix_mem hδ hs)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
