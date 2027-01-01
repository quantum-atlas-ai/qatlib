/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Attainment.Unmarked
public import Qatlib.Papers.RecurGrover00.MainResults.Example.Input

@[expose] public section

/-!
# Normalized preparations realizing the specified phase adjustment at all weights
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Attainment

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- Rotate just the marked coordinate of the reference by the argument
difference prescribed after Eq. (4.17). -/
def input (β w : ℝ) : QState Example.Register :=
  Sum.elim (fun _ => sqrt w * phase ((pi-β)/2)) (fun _ => sqrt (1-w))

/-- The rotation preserves normalization for every reference weight. -/
theorem input_norm (β : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) : Normalized (input β w) := by
  rw [Normalized,Fintype.sum_sum_type]
  simp only [input,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,norm_mul,phase_norm,
    mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hw,
    Real.sq_sqrt (sub_nonneg.mpr hu)]
  ring

/-- A one-label sector has the prescribed mean after multiplying its
reference coordinate by the desired ratio. -/
theorem one_mean {u : ℝ} (hu : 0 < u) (x : ℂ) :
    mean (fun _ : Unit => (sqrt u:ℂ)) (fun _ => (sqrt u:ℂ)*x) = x := by
  have hn : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hs : (sqrt u:ℂ)^2 = u := by exact_mod_cast Real.sq_sqrt hu.le
  simp only [mean,overlap,mass,Fintype.sum_unique,Complex.star_def,Complex.conj_ofReal,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hu.le]
  rw [div_eq_iff hn,← mul_assoc,← sq,hs,mul_comm]

/-- Both weighted means have unit modulus, and their arguments enforce
exactly the phase prescribed by the paper. -/
theorem input_data (hw : 0 < w) (hu : w < 1) (hb : 0 < β) (hb' : β < 2*pi) :
    let η := Example.reference w
    let a := input β w
    let x := k η a
    let y := l η a
    ‖x‖ = 1 ∧ y = 1 ∧ β = pi - 2 * (x.arg-y.arg) ∧ relative β x y = 0 := by
  intro η a x y
  have hx : x = phase ((pi-β)/2) := one_mean hw _
  have hy : y = 1 := by
    have hh := one_mean (sub_pos.mpr hu) 1
    simp only [mul_one] at hh
    exact hh
  have hθ : x.arg = (pi-β)/2 := by
    rw [hx,cartesian,Complex.ofReal_cos,Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I (θ := (pi-β)/2)
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have he : β = pi - 2 * (x.arg-y.arg) := by rw [hθ,hy,Complex.arg_one]; ring
  exact ⟨by rw [hx,phase_norm],hy,he,he.symm ▸ Match.adjustment x y⟩

end Qatlib.Papers.RecurGrover00.MainResults.Attainment
