/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Cells
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Inserting one polynomial into a matched open cell

Signs at the two endpoints and a common derivative sign on the interior
determine whether a new internal zero must be inserted.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Set

variable {f g : ℝ → ℝ} {a b c d : ℝ}

/-- Either all open points match, or an interior root divides each side
into two matching open intervals. -/
def Crossing (f g : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  let F x y := Same (f x) (g y)
  Across F a b c d ∨
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo c d,
      f x = 0 ∧ g y = 0 ∧ f a ≠ 0 ∧ Across F a x c y ∧ Across F x b y d

private theorem root (ab : a < b) (hf : Continuous f) (u : f a < 0) (v : 0 < f b) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc ab.le hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨u.le, v.le⟩)
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, hx'⟩
  · rintro rfl
    exact u.ne hx'
  rintro rfl
  exact v.ne' hx'

private theorem rising (ab : a < b) (cd : c < d) (hf : Continuous f) (hg : Continuous g)
    (l : Same (f a) (g c)) (r : Same (f b) (g d))
    (mf : StrictMonoOn f (Icc a b)) (mg : StrictMonoOn g (Icc c d)) :
    Crossing f g a b c d := by
  by_cases u : f a < 0
  · by_cases v : 0 < f b
    · obtain ⟨x,hx,hf'⟩ := root ab hf u v
      obtain ⟨y,hy,hg'⟩ := root cd hg (l.1.mp u) (r.2.mp v)
      refine Or.inr ⟨x,hx,y,hy,hf',hg',u.ne,?_,?_⟩
      · intro s hs t ht
        exact Same.neg ((mf ⟨hs.1.le,(hs.2.trans hx.2).le⟩ (Ioo_subset_Icc_self hx)
          hs.2).trans_eq hf') ((mg ⟨ht.1.le,(ht.2.trans hy.2).le⟩ (Ioo_subset_Icc_self hy)
          ht.2).trans_eq hg')
      intro s hs t ht
      exact Same.pos (hf'.symm.trans_lt (mf (Ioo_subset_Icc_self hx)
        ⟨(hx.1.trans hs.1).le,hs.2.le⟩ hs.1)) (hg'.symm.trans_lt (mg (Ioo_subset_Icc_self hy)
          ⟨(hy.1.trans ht.1).le,ht.2.le⟩ ht.1))
    refine Or.inl fun x hx y hy => Same.neg ?_ ?_
    · exact (mf (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr ab.le) hx.2).trans_le (le_of_not_gt v)
    exact (mg (Ioo_subset_Icc_self hy) (right_mem_Icc.mpr cd.le) hy.2).trans_le
      (le_of_not_gt (mt r.2.mpr v))
  refine Or.inl fun x hx y hy => Same.pos ?_ ?_
  · exact (le_of_not_gt u).trans_lt (mf (left_mem_Icc.mpr ab.le) (Ioo_subset_Icc_self hx) hx.1)
  exact (le_of_not_gt (mt l.1.mpr u)).trans_lt
    (mg (left_mem_Icc.mpr cd.le) (Ioo_subset_Icc_self hy) hy.1)

private theorem unneg (h : Crossing (fun x => -f x) (fun y => -g y) a b c d) :
    Crossing f g a b c d := by
  rcases h with i|⟨x,hx,y,hy,hf,hg,n,l,r⟩
  · exact Or.inl fun x hx y hy => by simpa using (i x hx y hy).opposite
  refine Or.inr ⟨x,hx,y,hy,neg_eq_zero.mp hf,neg_eq_zero.mp hg,?_,?_,?_⟩
  · simpa using n
  · exact fun s hs t ht => by simpa using (l s hs t ht).opposite
  exact fun s hs t ht => by simpa using (r s hs t ht).opposite

private theorem flat (hf : Differentiable ℝ f)
    (h : ∀ x ∈ Ioo a b, deriv f x = 0) (x : ℝ) (hx : x ∈ Ioo a b) : f x = f a := by
  obtain ⟨y,hy,e⟩ := exists_deriv_eq_slope f hx.1 hf.continuous.continuousOn hf.differentiableOn
  rw [h y ⟨hy.1, hy.2.trans hx.2⟩] at e
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr hx.1.ne'))

/-- The one-cell insertion step uses only the derivative signs and
the values of the new test at existing cuts. -/
theorem crossing (ab : a < b) (cd : c < d)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (l : Same (f a) (g c)) (r : Same (f b) (g d))
    (i : Across (fun x y => Same (deriv f x) (deriv g y)) a b c d) :
    Crossing f g a b c d := by
  obtain ⟨x,hx⟩ := exists_between ab
  obtain ⟨y,hy⟩ := exists_between cd
  rcases lt_trichotomy (deriv f x) 0 with hn|hz|hp
  · have ht := (i x hx y hy).1.mp hn
    apply unneg
    apply rising ab cd hf.continuous.neg hg.continuous.neg l.opposite r.opposite
    · exact (strictAntiOn_of_deriv_neg (convex_Icc a b) hf.continuous.continuousOn
        fun t h => (i t (by rwa [interior_Icc] at h) y hy).1.mpr ht).neg
    exact (strictAntiOn_of_deriv_neg (convex_Icc c d) hg.continuous.continuousOn
      fun t h => (i x hx t (by rwa [interior_Icc] at h)).1.mp hn).neg
  · have ht := (i x hx y hy).eq_zero.mp hz
    refine Or.inl fun s hs t ht' => ?_
    change Same (f s) (g t)
    rw [flat hf (fun z h => (i z h y hy).eq_zero.mpr ht) s hs,
      flat hg (fun z h => (i x hx z h).eq_zero.mp hz) t ht']
    exact l
  have ht := (i x hx y hy).2.mp hp
  apply rising ab cd hf.continuous hg.continuous l r
  · exact strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuous.continuousOn
      fun t h => (i t (by rwa [interior_Icc] at h) y hy).2.mpr ht
  exact strictMonoOn_of_deriv_pos (convex_Icc c d) hg.continuous.continuousOn
    fun t h => (i x hx t (by rwa [interior_Icc] at h)).2.mp hp

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
