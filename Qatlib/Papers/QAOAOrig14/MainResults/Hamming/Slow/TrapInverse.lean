/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground and reduced-inverse localization throughout the prefix
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


variable {A F : Op n} {K : ℝ}

/-- The actual auxiliary energy has a uniform bound in norm. -/
theorem early_energy (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |groundEnergy ((early hr hδ).H s)| ≤ 6*(n:ℝ)^3 ∧
    |groundEnergy ((early hr hδ).H s)| ≤ (1-δ)*s*trial 3 n+1 := by
  have hn := hr.1
  have hu := prefix_mem hδ hs
  have hg := (ground_isLeast (lift_self (well_self n ((1-δ)*s)))).1
  have he := aux_range (by omega : 4 ≤ n) hu hg
  rw [early_eq,aux,abs_of_nonneg he.1]
  exact ⟨he.2,well_ground hr hu⟩

/-- Localization for a shifted auxiliary equation with a known source. -/
theorem early_shift (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (he : (early hr hδ).Z s*A = F)
    (ha : ‖A‖ ≤ K) (hf : Localized F K) : Localized A K := by
  let e := groundEnergy ((early hr hδ).H s)
  have hsc : (e:ℂ) • A = e • A := by
    ext v i
    exact Complex.coe_smul e (A v i)
  have hh : aux n ((1-δ)*s)*A = A*((e:ℂ) • (1 : Op n))+F := by
    rw [← early_eq hr hδ,mul_smul_comm,mul_one,← he,Data.Z,shifted,sub_mul,
      smul_mul_assoc,one_mul,hsc]
    exact (add_sub_cancel _ _).symm
  have hb : ‖(e:ℂ) • (1 : Op n)‖ ≤ (1-δ)*s*trial 3 n+1 := by
    rw [norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (early_energy hr hδ hs).2
  exact localize hr.1 (prefix_mem hδ hs) hh hb ha hf

/-- Complete ground projection, uniformly exponentially localized
at every depth of the forbidden interval. -/
theorem early_local (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : Localized ((early hr hδ).P s) 1 :=
  early_shift hr hδ hs ((early hr hδ).isolated s hs).shift_proj
    ((early hr hδ).isolated s hs).proj_norm.le (local_zero zero_le_one)

/-- Applying the reduced inverse does not increase the global norm
in this size regime. -/
theorem inverse_norm (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : ‖(early hr hδ).R s‖ ≤ 1 :=
  ((early hr hδ).isolated _ hs).reduced_le.trans (inv_le_one_of_one_le₀ (early_gap hr hδ))

/-- Inverting once on the excited subspace transports exponential
localization, with a cost of at most the source norm. -/
theorem early_inverse (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hk : 0 ≤ K) (hf : Localized F K) :
    Localized ((early hr hδ).R s * F) (K+‖F‖) := by
  let D := early hr hδ
  have he : D.Z s * (D.R s*F) = F-D.P s*F := by
    have h : D.Z s*D.R s = 1-D.P s := (D.isolated _ hs).shift_reduced
    rw [← mul_assoc,h,sub_mul,one_mul]
  refine early_shift hr hδ hs he ?_ ?_
  · exact ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (inverse_norm hr hδ hs))).trans
      (le_add_of_nonneg_left hk)
  · simpa only [one_mul] using hf.sub ((early_local hr hδ hs).right F)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
