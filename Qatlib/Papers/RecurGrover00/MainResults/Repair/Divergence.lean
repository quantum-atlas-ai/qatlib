/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Signs
public import Qatlib.Papers.RecurGrover00.MainResults.Example.Original

@[expose] public section

/-!
# Sign discrepancy for the standard normalized reference input
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Repair

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

/-- For the ordinary sign rotation and the reference state as input, the
same residual occurs in both printed coefficients. -/
theorem discrepancy (hw : 0 < w) (hu : w < 1) :
    2*sqrt w * ‖z₁ pi pi w 1 1 - mode pi w 1 1 1‖ = sqrt (1-w) + 1 ∧
    2*sqrt w * ‖z₂ pi pi w 1 1 - mode pi w 1 1 (-1)‖ = sqrt (1-w) + 1 := by
  have h := mode_errors hw hu (show 0 < sin (pi/2) by simp) 1 1
  have hh : transfer pi w 1 1 - printed pi 1 =
      phase (-(pi/2))*((sqrt (1-w)+1:ℝ):ℂ) := by
    rw [sign_transfer hw hu,negative,lead,scale,Complex.ofReal_add,Complex.ofReal_one]
    ring
  rw [hh,norm_mul,phase_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ sqrt (1-w)+1)] at h
  exact h

/-- No weight-independent error bound for (4.15) with the specified labels.
The input here is U applied to the designated basis vector, with no spectators. -/
theorem sign_counterexample (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) :
    ∃ η : QState Example.Register,
      let w := mass (good η)
      Normalized η ∧ 0 < w ∧ w < δ ∧ k η η = 1 ∧ l η η = 1 ∧
        C < ‖z₁ pi pi w 1 1 - mode pi w 1 1 1‖ ∧
        C < ‖z₂ pi pi w 1 1 - mode pi w 1 1 (-1)‖ := by
  let ε := 1/(2*(C+1))
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨n,hn,hp,hu⟩ := Example.arbitrarily_small (show 0 < min δ (ε^2) by positivity)
  let w := Example.chosen n
  have hh : sqrt w < ε := (Real.sqrt_lt hp.le he.le).mpr (lt_min_iff.mp hu).2
  have ht := (lt_div_iff₀ (by positivity : 0 < 2*(C+1))).mp hh
  have hq : w < 1 := (Example.chosen_bounds hn).2.1
  have hη := Example.normalized_ref hp.le hq.le
  have ho := optimal _ hη (by rwa [Example.weight hp.le]) (by rwa [Example.weight hp.le])
  refine ⟨Example.reference w, hη, ?_, ?_, ho.1,ho.2.1,?_⟩
  · rwa [Example.weight hp.le]
  · rw [Example.weight hp.le];exact (lt_min_iff.mp hu).1
  rw [Example.weight hp.le]
  obtain ⟨h₁,h₂⟩ := discrepancy hp hq
  have hx : 2*sqrt w*C < sqrt (1-w) + 1 := by
    linarith [Real.sqrt_nonneg w, Real.sqrt_nonneg (1-w)]
  exact ⟨lt_of_mul_lt_mul_left (hx.trans_eq h₁.symm) (by positivity),
    lt_of_mul_lt_mul_left (hx.trans_eq h₂.symm) (by positivity)⟩

end Qatlib.Papers.RecurGrover00.MainResults.Repair
