/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Integration against a bounded energy slope without endpoint derivatives
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Set
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A B K : ℝ} {F : ℝ → V} {q : ℝ → ℝ}

private theorem fence {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hab : a ≤ b) (hA : 0 ≤ A) (hk : 0 ≤ K)
    (hc : ContinuousOn F (Icc (0:ℝ) 1))
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ F s ∧
      DifferentiableAt ℝ q s ∧ |q s| ≤ B ∧ ‖deriv F s‖ ≤ A-K*deriv q s) :
    ‖F b-F a‖ ≤ A+2*K*B := by
  let G (t : ℝ) := A*(t-a)-K*(q t-q a)
  have ht (t : ℝ) (h : t ∈ Icc a b) : t ∈ Ioo (0:ℝ) 1 :=
    ⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩
  have hm (t : ℝ) (h : t ∈ Ico a b) : t ∈ Ioo (0:ℝ) 1 :=
    ht _ ⟨h.1,h.2.le⟩
  have hc' : ContinuousOn (fun t => F t-F a) (Icc a b) :=
    (hc.mono (Icc_subset_Icc ha.1.le hb.2.le)).sub continuousOn_const
  have hd' (t : ℝ) (h : t ∈ Ico a b) :
      HasDerivWithinAt (fun u => F u-F a) (deriv F t) (Ici t) t :=
    ((hd _ (hm t h)).1.hasDerivAt.sub_const _).hasDerivWithinAt
  have hi : ‖F a-F a‖ ≤ G a := by simp [G]
  have hg (t : ℝ) (h : t ∈ Icc a b) : HasDerivAt G (A-K*deriv q t) t := by
    simpa only [G,mul_one] using! (((hasDerivAt_id' t).sub_const a).const_mul A).sub
      ((((hd _ (ht t h)).2.1.hasDerivAt).sub_const (q a)).const_mul K)
  have hj : ContinuousOn G (Icc a b) := fun t h => (hg t h).continuousAt.continuousWithinAt
  have hl := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (B' := fun t => A-K*deriv q t) hc' hd' hi hj
    (fun t h => (hg _ ⟨h.1,h.2.le⟩).hasDerivWithinAt)
    (fun _ h => (hd _ (hm _ h)).2.2.2) (right_mem_Icc.mpr hab)
  have hx : q a-q b ≤ 2*B := by
    linarith only [(abs_le.mp (hd _ ha).2.2.1).2,(abs_le.mp (hd _ hb).2.2.1).1]
  apply hl.trans
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hx hk,
    mul_le_mul_of_nonneg_left (show b-a ≤ 1 by linarith [ha.1,hb.2]) hA]

/-- Integrate a derivative estimate involving the change in a
bounded scalar quantity. Only the observed curve needs continuity
at the endpoints, so no boundary derivative of the energy is presumed. -/
theorem accumulated (hA : 0 ≤ A) (hk : 0 ≤ K)
    (hc : ContinuousOn F (Icc (0:ℝ) 1))
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ F s ∧
      DifferentiableAt ℝ q s ∧ |q s| ≤ B ∧ ‖deriv F s‖ ≤ A-K*deriv q s) :
    ‖F 1-F 0‖ ≤ A+2*K*B := by
  have ht : ContinuousOn F (closure (Ioo (0:ℝ) 1)) := by rwa [closure_Ioo zero_ne_one]
  have h (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      ‖F y-F x‖ ≤ A+2*K*B := by
    rcases le_total x y with h|h
    · exact fence hx hy h hA hk hc hd
    rw [norm_sub_rev]
    exact fence hy hx h hA hk hc hd
  have hh (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖F 1-F x‖ ≤ A+2*K*B := by
    apply le_on_closure (h x hx) (ht.sub continuousOn_const).norm continuousOn_const
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  apply le_on_closure hh (continuousOn_const.sub ht).norm continuousOn_const
  rw [closure_Ioo zero_ne_one]
  exact left_mem_Icc.mpr zero_le_one

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
