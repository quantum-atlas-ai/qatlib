/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.EnergyScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Minimum-gap comparisons for changes of field

A positive change d of the initial field scales the minimum gap by
a factor between min(1,d) and max(1,d). We apply this to the driver
in Eq. (18) of arXiv:quant-ph/0201031v1 and to the unspecified field
in Section 5. The proof allows arbitrary locations of the infimum.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults

open Matrix

private theorem value_bounds (d : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (1-s)*d+s ∈ Set.Icc (min 1 d) (max 1 d) := by
  have hx : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) d) hx,
      mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) d) hs.1]
  · linarith [mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) d) hx,
      mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) d) hs.1]

private theorem inverse_parameter {d t : ℝ} (hd : 0 < d) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, s / ((1-s)*d+s) = t := by
  let b := (1-t) + d*t
  have hb : 0 < b := by
    rcases ht.2.eq_or_lt with h|h
    · simpa [b,h] using hd
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hd.le ht.1)
  let s := d*t/b
  have hs : s ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg hd.le ht.1) hb.le,
    (div_le_one hb).mpr (le_add_of_nonneg_left (sub_nonneg.mpr ht.2))⟩
  have ha := lt_of_lt_of_le (lt_min zero_lt_one hd) (value_bounds d hs).1
  refine ⟨s,hs,(div_eq_iff ha.ne').mpr ?_⟩
  unfold s
  field_simp
  unfold b
  ring

private theorem lower {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : sInf (f '' Set.Icc (0:ℝ) 1) ≤ f s := by
  have hb : BddBelow (f '' Set.Icc (0:ℝ) 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact hf t
  exact csInf_le hb ⟨s,hs,rfl⟩

/-- Bound both infima by transporting the gap in both directions.
The constants are independent of the dimension and final cost. -/
theorem reparameterized_minima {f g : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    {d : ℝ} (hd : 0 < d)
    (he : ∀ s ∈ Set.Icc (0:ℝ) 1, g s = ((1-s)*d+s) * f (s/((1-s)*d+s))) :
    let u := sInf (f '' Set.Icc (0:ℝ) 1)
    let v := sInf (g '' Set.Icc (0:ℝ) 1)
    min 1 d * u ≤ v ∧ v ≤ max 1 d * u := by
  intro u v
  have hn : (Set.Icc (0:ℝ) 1).Nonempty := ⟨0,le_rfl,zero_le_one⟩
  constructor
  · apply le_csInf (hn.image g)
    rintro _ ⟨s,hs,rfl⟩
    have ha := lt_of_lt_of_le (lt_min zero_lt_one hd) (value_bounds d hs).1
    have ht : s/((1-s)*d+s) ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 ha.le,
      (div_le_one ha).mpr (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs.2) hd.le))⟩
    rw [he s hs]
    exact (mul_le_mul_of_nonneg_left (lower hf ht) (le_min zero_le_one hd.le)).trans
      (mul_le_mul_of_nonneg_right (value_bounds d hs).1 (hf _))
  · have hp := lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) d)
    rw [mul_comm,← div_le_iff₀ hp]
    apply le_csInf (hn.image f)
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨s,hs,h⟩ := inverse_parameter hd ht
    rw [div_le_iff₀ hp,mul_comm]
    refine (lower hg hs).trans ?_
    rw [he s hs,h]
    exact mul_le_mul_of_nonneg_right (value_bounds d hs).2 (hf _)

/-- Compare the Section 5 minimum at a specified positive field with
the minimum for one unit of transverse drive per bit. -/
theorem spike_minimum_bounds (n : ℕ) {d : ℝ} (hd : 0 < d) :
    let u := sInf (spikeFieldGap n 1 '' Set.Icc (0:ℝ) 1)
    let v := sInf (spikeFieldGap n d '' Set.Icc (0:ℝ) 1)
    min 1 d * u ≤ v ∧ v ≤ max 1 d * u :=
  reparameterized_minima (fun _ => lowTwoGapD_nonneg _ _) (fun _ => lowTwoGapD_nonneg _ _)
    hd (fun _ hs => spike_gap_scale n hd hs)

/-- The earlier symmetric path remains Hermitian. -/
theorem legacySymmetric_isHermitian (q n : ℕ) (s : ℝ) : (legacySymmetric q n s).IsHermitian := by
  unfold legacySymmetric legacyDriver
  exact (((unitDriver_isHermitian n).smul (k := ((n:ℝ)-1)/2) (by simp [IsSelfAdjoint])).smul
    (by simp [IsSelfAdjoint])).add ((symHP_isHermitian q n).smul (by simp [IsSelfAdjoint]))

/-- The two lowest levels in the earlier symmetric interpolation. -/
def legacyGapAt (q n : ℕ) (s : ℝ) :=
  lowTwoGapD (legacySymmetric q n s) (legacySymmetric_isHermitian q n s)

/-- Correcting the missing factor n−2 in the initial term changes
the minimum gap by a factor in the interval [1,n−2]. -/
theorem symmetric_minimum_bounds (q n : ℕ) (hn : 3 ≤ n) :
    let u := sInf (legacyGapAt q n '' Set.Icc (0:ℝ) 1)
    u ≤ symGap q n ∧ symGap q n ≤ ((n:ℝ)-2) * u := by
  let d := (n:ℝ)-2
  have hd : 1 ≤ d := by unfold d; linarith [show (3:ℝ) ≤ n by exact_mod_cast hn]
  have he (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      symGapAt q n s = ((1-s)*d+s) * legacyGapAt q n (s/((1-s)*d+s)) := by
    let a := (1-s)*d+s
    have ha : 0 < a := lt_of_lt_of_le (lt_min zero_lt_one (zero_lt_one.trans_le hd))
      (value_bounds d hs).1
    have he : a * (s/a) = s := mul_div_cancel₀ s ha.ne'
    have h₁ : a * (1 - s/a) = (1-s)*d := by
      rw [mul_sub,mul_one,he]
      unfold a
      ring
    have hm : symH q n s = a • legacySymmetric q n (s/a) := by
      rw [symH,triple_driver (by omega : 1 ≤ n),legacySymmetric,smul_add,smul_smul,
        smul_smul,smul_smul,h₁,he]
    exact affine_gap (legacySymmetric_isHermitian q n (s/a)) (symH_isHermitian q n s)
      (c := 0) ha.le (by rw [hm,zero_smul,add_zero])
  have hr := reparameterized_minima (f := legacyGapAt q n) (g := symGapAt q n)
    (fun _ => lowTwoGapD_nonneg _ _) (fun _ => lowTwoGapD_nonneg _ _)
    (zero_lt_one.trans_le hd) he
  simpa only [min_eq_left hd,max_eq_right hd,one_mul,symGap,d] using hr

end Qatlib.Papers.AdiabVsAnn02.MainResults
