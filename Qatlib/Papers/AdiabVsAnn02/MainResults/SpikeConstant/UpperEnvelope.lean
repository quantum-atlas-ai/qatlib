/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Overlap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.LocalMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sharp asymptotic upper envelope for the true minimum

The gap at exact resonance is a feasible upper bound. The finite
resolvent estimate is divided only after the correcting denominator
has become positive.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open QuantumSpike Filter Real Set
open scoped Topology

/-- Upper comparison, in units of √m times an energy. -/
def upper (d : ℝ) (m : ℕ) :=
  2 * resonance d * (3/2 * (√(m:ℝ) * atom m (1/4))) / (3/4 - 36/√(m:ℝ))

private theorem normalize {r : ℝ} (hr : 0 < r) (x z : ℝ) (h : r^2 = x) :
    r * (r * z * (3/4-36/r)) = z * (3*x/4-36*r) := by
  rw [← h]
  field_simp

private theorem comparison {m : ℕ} (hm : 1600 ≤ m) {d : ℝ} (hd : 0 < d) :
    √(m:ℝ) * spikeFieldGap (4*m) d (resonance d) * (3/4-36/√(m:ℝ)) ≤
      2 * resonance d * (3/2 * (√(m:ℝ) * atom m (1/4))) := by
  have hx : 0 < m := by omega
  have hr : 0 < √(m:ℝ) := by positivity
  have hh := sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have hs := resonance_mem hd
  have hp := scale_pos hd (show resonance d ∈ Ico (0:ℝ) 1 from ⟨hs.1.le,hs.2⟩)
  have he : scale d (resonance d) * deficit m d = spikeFieldGap (4*m) d (resonance d) :=
    mul_div_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ hr
  rw [normalize hr _ _ hh,← he,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (resonance_bound hm hd) hp.le).trans_eq
  rw [resonance_scale hd]
  linarith only [congrArg (fun x : ℝ => 3*resonance d*atom m (1/4)*x) hh]

private theorem correction :
    Tendsto (fun m : ℕ => 3/4 - 36/√(m:ℝ)) atTop (𝓝 (3/4)) := by
  simpa using ((tendsto_const_nhds (x := (36:ℝ))).div_atTop grows).const_sub (3/4)

/-- Eventual upper bound for the minimum over the full closed path. -/
theorem upper_bound {d : ℝ} (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, √(m:ℝ) * minimumGap (4*m) d ≤ upper d m := by
  have hb (m : ℕ) : BddBelow (spikeFieldGap (4*m) d '' Icc (0:ℝ) 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact lowTwoGapD_nonneg _ _
  have hs := resonance_mem hd
  filter_upwards [eventually_ge_atTop 1600,
    correction.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 3/4))] with m hm h
  have hl : minimumGap (4*m) d ≤ spikeFieldGap (4*m) d (resonance d) :=
    csInf_le (hb m) ⟨_,⟨hs.1.le,hs.2.le⟩,rfl⟩
  exact (mul_le_mul_of_nonneg_left hl (sqrt_nonneg _)).trans
    ((le_div_iff₀ h).mpr (comparison hm hd))

/-- Limit of the upper envelope. -/
theorem upper_limit (d : ℝ) :
    Tendsto (upper d) atTop (𝓝 (4 * resonance d * central)) := by
  have h := ((atom_limit.const_mul (3/2)).const_mul (2*resonance d)).div correction
    (by norm_num)
  rw [show 2*resonance d*(3/2*central)/(3/4) = 4*resonance d*central by ring] at h
  exact h

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
