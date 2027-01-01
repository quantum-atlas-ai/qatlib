/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Match.Vanishing
public import Qatlib.Papers.RecurGrover00.MainResults.Schedule.Time

@[expose] public section

/-!
# The physical orbit of an initially unmarked address under sign rotations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Schedule

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Match

/-- Exact sign-rotation frequency at one quarter marked reference weight. -/
theorem frequency : ω pi pi (1/4) = pi/3 := by
  have h : cosine pi pi (1/4) = cos (pi/3) := by
    rw [cosine,show (pi+pi)/2 = pi by ring,sub_self,zero_div,Real.cos_zero,
      Real.cos_pi,Real.cos_pi_div_three]
    norm_num
  rw [ω,h,Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- The actual measured probability for a normalized unmarked basis input
is a pure squared sine for every interior weight. -/
theorem unmarked (hw : 0 < w) (hu : w < 1) (n : ℕ) :
    generalizedSuccess pi pi (Example.reference w) outside n = sin (ω pi pi w*n)^2 := by
  let η := Example.reference w
  have hη := Example.normalized_ref hw.le hu.le
  have he := Example.weight hw.le
  obtain ⟨hx,hr,hy,_⟩ := outside_data hw hu
  have ht := Equal.time pi η outside hη (by rwa [he]) (by rwa [he])
    (show 0 < sin (pi/2) by simp) n
  dsimp only at ht
  rw [he,hx,show scale w 0 = 0 from mul_zero _,mul_zero,zero_add,
    Repair.sign_transfer hw hu] at ht
  rw [readout,success,Component.marked,Component.split (good η) (good _),he,
    (variance_law pi pi η outside n).1,hr,zero_add]
  change w * ‖k η (orbit pi pi η outside n)‖^2 = _
  have hz : ∀ u, w * ‖u‖^2 = ‖scale w u‖^2 := by
    intro u;rw [scale_norm,mul_pow,Real.sq_sqrt hw.le]
  rw [hz,ht,norm_mul,norm_pow,norm_neg,phase_norm,one_pow,one_mul,norm_mul,norm_mul,
    Complex.norm_I,one_mul,lead_norm,mul_pow,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hu.le),
    hy,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- The three possible residues leave the real maximum inaccessible. -/
theorem missed (n : ℕ) : sin (pi/3*n)^2 ≤ 3/4 := by
  let x := 2*(pi/3*n)
  have he : cos (3*x) = 1 := by
    rw [show 3*x = n*(2*pi) by unfold x;ring, Real.cos_nat_mul_two_pi]
  rw [Real.cos_three_mul] at he
  have hh : (cos x - 1)*(2*cos x+1)^2 = 0 := by linarith
  have hb : -(1/2) ≤ cos x := by
    rcases mul_eq_zero.mp hh with h|h
    · linarith
    · linarith [sq_eq_zero_iff.mp h]
  have hw := one_sub_cos_two_sin_sq x
  rw [show x/2 = pi/3*n by unfold x;ring] at hw
  linarith

end Qatlib.Papers.RecurGrover00.MainResults.Schedule
