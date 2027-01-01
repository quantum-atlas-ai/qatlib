/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Duality
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Tracking
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform speed of the simple ground projection on the open interval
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

/-- Both the rescaled data and the original coordinates give the same projection. -/
theorem projection_eq (hr : Prepared n) (hd : δ ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    (longRun hr hd).P t = band n ((1-δ)*t) := by
  rw [Data.P,longRun_eq,band]

/-- The potentially singular reduced inverse on a ground-state derivative
is controlled before taking the operator norm. -/
theorem drive_bound (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖response n s*velocity n*band n s‖ ≤ 1320*(n:ℝ)^10 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h : band n s (band n s v) = band n s v :=
    DFunLike.congr_fun (at_time hr hs).idempotent v
  have he : aux n s (band n s v) = groundEnergy (aux n s) • band n s v :=
    ((at_time hr hs).fixes_iff _).mp h
  exact (stable_response hr hs he).trans
    (mul_le_mul_of_nonneg_left (band_bound hr hs v) (by positivity))

/-- Speed bound on a rescaled prefix, retaining the rescaling factor. -/
theorem rescaled_speed (hr : Prepared n) (hd : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖deriv (longRun hr hd).P s‖ ≤ (1-δ)*(2640*(n:ℝ)^10) := by
  have ht := sub_pos.mpr hd.2
  have hs' : (1-δ)*s ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos ht hs.1,(mul_lt_mul_of_pos_left hs.2 ht).trans_le (by linarith [hd.1])⟩
  have hc : coupling (longRun hr hd) s =
      (1-δ) • (response n ((1-δ)*s)*velocity n*band n ((1-δ)*s)) := by
    rw [coupling,Data.R,longRun_eq,projection_eq,show (longRun hr hd).B = (1-δ) • velocity n
      by rfl,mul_smul_comm,smul_mul_assoc,response]
  refine (projection_speed _ hs).trans ?_
  rw [hc,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  linarith only [mul_le_mul_of_nonneg_left (drive_bound hr hs') ht.le]

/-- Change coordinates inside a prefix ending strictly later than s.
No assertion about the two-dimensional endpoint projection is needed. -/
theorem band_speed (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (band n) s ∧ ‖deriv (band n) s‖ ≤ 2640*(n:ℝ)^10 := by
  let d := (1-s)/2
  have hd : d ∈ Ioo (0:ℝ) 1 := by
    unfold d
    constructor <;> linarith [hs.1,hs.2]
  have ht := sub_pos.mpr hd.2
  have hs' : s/(1-d) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hs.1 ht,(div_lt_one ht).mpr (by unfold d;linarith [hs.2])⟩
  let D := longRun hr hd
  have h : HasDerivAt (fun t : ℝ => t/(1-d)) (1/(1-d)) s :=
    (hasDerivAt_id' s).div_const _
  have hg : D.P ∘ (fun t : ℝ => t/(1-d)) = band n := by
    funext t
    rw [Function.comp_apply,show D=longRun hr hd from rfl,projection_eq,mul_div_cancel₀ _ ht.ne']
  have hh := ((D.derivative_P hs').differentiableAt.hasDerivAt).scomp s h
  rw [hg] at hh
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(1-d))]
  have hb := mul_le_mul_of_nonneg_left (rescaled_speed hr hd hs')
    (by positivity : 0 ≤ 1/(1-d))
  rw [← mul_assoc,one_div,inv_mul_cancel₀ ht.ne',one_mul] at hb
  rw [one_div]
  exact hb

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
