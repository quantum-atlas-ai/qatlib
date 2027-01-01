/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeProfileRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The matched inverse-square-root upper bound

This is an estimate for the true minimum in Eq. (33). It does
not assume that the particular parameter used for the upper
bound minimizes the gap at any finite size.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Real Set Tunneling
variable {m : ℕ} {d : ℝ}

private theorem calibrated (hd : 0 < d) (m w : ℕ) :
    wall (4*m) (resonance d) w =
      scale d (resonance d)*(if w=m then 3*(m:ℝ)/2 else 0) := by
  rw [wall,show 4*m/4=m by omega,resonance_scale hd]
  split
  · rename_i h
    subst w
    push_cast
    ring
  · ring

private theorem physical (hm : 0 < m) (hd : 0 < d) {R : ℝ} (hR : 64 ≤ R)
    (hr : R^2=4*m) (w : ℕ) (hw : w ≤ 4*m) :
    let s := resonance d
    (offset (4*m) d s+scale d s-scale d s*(40/R))*candidate m R w ≤
      operator (4*m) d s (candidate m R) w := by
  intro s
  have hs := resonance_mem hd
  have hp := scale_pos hd (show s ∈ Ico (0:ℝ) 1 from ⟨hs.1.le,hs.2⟩)
  have hh := mul_le_mul_of_nonneg_left (candidate_row hm hw hR hr) hp.le
  unfold s at *
  rw [operator,resonance_bias hd,calibrated hd]
  linarith only [hh]

/-- At the exact field-dependent resonance, the positive test bounds
the true gap by 40 times the single-bit scale divided by √n. -/
theorem resonance_upper (hm : 1024 ≤ m) (hd : 0 < d) :
    spikeFieldGap (4*m) d (resonance d) ≤
      scale d (resonance d)*(40/√((4*m:ℕ):ℝ)) := by
  let R := √((4*m:ℕ):ℝ)
  have hr : R^2 = 4*m := by unfold R; rw [sq_sqrt (by positivity)]; push_cast; rfl
  have hR : 64 ≤ R := by
    apply le_of_sq_le_sq _ (by unfold R; positivity)
    rw [hr]
    linarith [show (1024:ℝ) ≤ m by exact_mod_cast hm]
  have hp (w : ℕ) (_ : w ≤ 4*m) : 0 < candidate m R w :=
    lt_of_lt_of_le (by positivity) (shape_lower hR (abs_nonneg _))
  exact upper_test (by omega) hd hp (physical (by omega) hd hR hr)

/-- The minimum of the actual ordered gap is bounded above at order
n to the power −1/2 uniformly for every positive field strength. -/
theorem minimum_upper (hm : 1024 ≤ m) (hd : 0 < d) :
    minimumGap (4*m) d ≤ 80/√((4*m:ℕ):ℝ) := by
  have hs := resonance_mem hd
  have hx : BddBelow (spikeFieldGap (4*m) d '' Icc (0:ℝ) 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact lowTwoGapD_nonneg _ _
  have h : minimumGap (4*m) d ≤ spikeFieldGap (4*m) d (resonance d) :=
    csInf_le hx ⟨_,⟨hs.1.le,hs.2.le⟩,rfl⟩
  apply (h.trans (resonance_upper hm hd)).trans
  rw [resonance_scale hd]
  exact (mul_le_mul_of_nonneg_right (by linarith [hs.2] : 2*resonance d ≤ 2)
    (by positivity : 0 ≤ 40/√((4*m:ℕ):ℝ))).trans_eq (by ring)

/-- Two-sided inverse-square-root order in the actual symmetric
sector for all n = 4m ≥ 4096. The lower constant remains uniform
over families of positive fields bounded away from zero. -/
theorem two_sided (hm : 1024 ≤ m) (hd : 0 < d) :
    min 1 d/384 ≤ √((4*m:ℕ):ℝ)*minimumGap (4*m) d ∧
    √((4*m:ℕ):ℝ)*minimumGap (4*m) d ≤ 80 := by
  have h : 0 < m := by omega
  have hp : 0 < √((4*m:ℕ):ℝ) := by positivity
  rw [mul_comm]
  constructor
  · rw [← div_le_iff₀ hp,div_div]
    exact minimum_lower h hd
  · exact (le_div_iff₀ hp).mp (minimum_upper hm hd)

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
