/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Field comparison after minimizing over the full path

Changing the starting field reparameterizes the interpolation and
scales the energy at each point. This gives an ordering of the
minimized gaps and a common upper comparison at any positive unit-field
test parameter.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open QuantumSpike Tunneling Set

private theorem feasible {s : ℝ} (n : ℕ) (d : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    minimumGap n d ≤ spikeFieldGap n d s := by
  have hb : BddBelow (spikeFieldGap n d '' Icc (0:ℝ) 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨w,_,rfl⟩
    exact lowTwoGapD_nonneg _ _
  exact csInf_le hb ⟨s,hs,rfl⟩

/-- Increasing a positive field cannot decrease the minimum gap. -/
theorem field_mono (n : ℕ) {d e : ℝ} (hd : 0 < d) (he : d ≤ e) :
    minimumGap n d ≤ minimumGap n e := by
  obtain ⟨s,hs,hm⟩ := spike_attains n e
  let a := (1-s)*(e/d)+s
  have ha : 1 ≤ a := by
    have hh := mul_le_mul_of_nonneg_left ((one_le_div hd).mpr he) (sub_nonneg.mpr hs.2)
    unfold a
    linarith only [hh]
  have hp := zero_lt_one.trans_le ha
  have ht : s/a ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr (hs.2.trans ha)⟩
  have hx : spikeField n e s = a • spikeField n d (s/a) := by
    have h₁ : a*((1-s/a)*d) = (1-s)*e := by
      rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ hp.ne']
      unfold a
      field_simp
      ring
    simp only [spikeField,smul_add,smul_smul,h₁,mul_div_cancel₀ _ hp.ne']
  have hg : spikeFieldGap n e s = a * spikeFieldGap n d (s/a) :=
    affine_gap (spikeField_isHermitian n d (s/a)) (spikeField_isHermitian n e s)
      (c := 0) hp.le (by rw [hx,zero_smul,add_zero])
  exact (feasible n d ht).trans ((le_mul_of_one_le_left (lowTwoGapD_nonneg _ _) ha).trans_eq
    (hg.symm.trans hm))

/-- A common upper bound at any field via a feasible unit-field point. -/
theorem field_upper (n : ℕ) {d t : ℝ} (hd : 0 < d) (ht : t ∈ Ioc (0:ℝ) 1) :
    minimumGap n d ≤ spikeFieldGap n 1 t / t := by
  let b := 1-t+d*t
  have hb : 0 < b := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hd ht.1)
  let s := d*t/b
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg hd.le ht.1.le) hb.le,
    (div_le_one hb).mpr (le_add_of_nonneg_left (sub_nonneg.mpr ht.2))⟩
  let a := (1-s)*d+s
  have ha : 0 < a := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hd.le)
    (div_pos (mul_pos hd ht.1) hb)
  have h : s/a = t := by
    apply (div_eq_iff ha.ne').mpr
    unfold a s
    field_simp
    unfold b
    ring
  apply (feasible n d hs).trans
  have hg : spikeFieldGap n d s = a * spikeFieldGap n 1 (s/a) := spike_gap_scale n hd hs
  have hm : a*t = s := by rw [← h,mul_div_cancel₀ _ ha.ne']
  rw [hg,h,le_div_iff₀ ht.1,mul_right_comm,hm]
  exact mul_le_of_le_one_left (lowTwoGapD_nonneg _ _) hs.2

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
