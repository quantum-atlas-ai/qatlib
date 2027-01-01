/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Match.Leading
public import Qatlib.Papers.RecurGrover00.MainResults.Example.Original

@[expose] public section

/-!
# Vanishing means and the distinction between leading and exact attainment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Match

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- With zero initial marked mean, the exact squared peak is reduced by
the ratio (1−w) divided by the squared common radius. -/
theorem empty_marked (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (y : ℂ) :
    radius β w ^ 2 * score (scale w 0) (transfer β w 0 y) = (1-w)^2*‖y‖^2 := by
  have hz : scale w 0 = 0 := mul_zero _
  have hh := transfer_eq hw hu hs 0 y
  rw [hz,mul_zero,zero_add] at hh
  have he := congrArg (fun v : ℂ => ‖v‖^2) hh
  rw [norm_mul,norm_mul,lead_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (radius_nonneg _ _),Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,mul_pow,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hu.le)] at he
  rw [hz,score,add_zero,sub_zero,add_self_div_two]
  linarith

/-- A state concentrated on the unmarked address has exactly zero initial
marked mean and zero variance on both sectors. -/
def outside : QState Example.Register := Sum.elim (fun _ => 0) (fun _ => 1)

/-- This is a unit input. -/
theorem outside_normalized : Normalized outside := by
  simp [Normalized,outside,Fintype.sum_sum_type]

/-- For the normalized state above the unmarked ceiling is one. -/
theorem outside_data (hw : 0 < w) (hu : w < 1) :
    let η := Example.reference w
    k η outside = 0 ∧ mass (residual (good η) (good outside)) = 0 ∧
      (1-w)*‖l η outside‖^2 = 1 ∧ mass (residual (bad η) (bad outside)) = 0 := by
  intro η
  have hg : good outside = fun _ => 0 := rfl
  have hk : mean (good η) (good outside) = 0 := by simp [hg,mean,overlap]
  have hr : mass (residual (good η) (good outside)) = 0 := by
    simp only [mass,Component.residual,hk,mul_zero,sub_zero]
    simp [hg]
  have hy : scale (1-w) (l η outside) = 1 := by
    unfold l η
    simp only [bad,Example.reference,outside,scale,mean,mass,overlap,
      Fintype.sum_unique, Sum.elim_inr, Complex.star_def,Complex.conj_ofReal,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (sub_nonneg.mpr hu.le),mul_one]
    rw [← mul_div_assoc,← sq,← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr hu.le)]
    exact div_self (by exact_mod_cast (sub_pos.mpr hu).ne')
  have hn := congrArg (fun x : ℂ => ‖x‖^2) hy
  rw [scale_norm,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hu.le),norm_one,one_pow] at hn
  have he := total_energy η outside (Example.normalized_ref hw.le hu.le) outside_normalized
  change k η outside = 0 at hk
  rw [hr,energy,Example.weight hw.le,hk,norm_zero,hn] at he
  exact ⟨hk,hr,hn,by linarith⟩

end Qatlib.Papers.RecurGrover00.MainResults.Match
