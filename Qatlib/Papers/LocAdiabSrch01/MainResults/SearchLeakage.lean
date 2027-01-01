/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchCoordinateFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform transition estimate for the two search schedules

Let `q` be the population of the upper level and `y` the transverse
coordinate. A weight `w` can be chosen so that `(w q - k y)' = w' q`.
The weight decreases and then increases as the gap crosses its minimum.
Comparing the two halves of the interval at a maximizer of `q` bounds
the actual excitation throughout the run. In [RolandCerf2002] the local
and linear schedules take `w = g` and `w = g³` respectively.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Set Filter

private theorem decreases {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ d ≤ 0) : f b ≤ f a := by
  have hh : ∀ x ∈ interior (Icc a b), DifferentiableAt ℝ f x ∧ deriv f x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    obtain ⟨d, h, hle⟩ := hd x hx
    exact ⟨h.differentiableAt, h.deriv.le.trans hle⟩
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (fun x hx => (hh x hx).1.differentiableWithinAt) (fun x hx => (hh x hx).2)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private theorem maximum_inequality {q y w : ℝ → ℝ} {T k a : ℝ} (ha : 0 < a)
    (hq : ContinuousOn q (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) (h₀ : q 0 = 0) (hy₀ : y 0 = 0)
    (hmin : ∀ t ∈ Icc 0 T, a ≤ w t)
    (hb : ∀ t ∈ Icc 0 T, y t ^ 2 ≤ 4*q t*(1-q t))
    (hd : ∀ t ∈ Ioo 0 T, ∃ d,
      HasDerivAt w d t ∧ HasDerivAt (fun u => w u * q u - k * y u) (d*q t) t ∧
      (t ≤ T/2 → d ≤ 0) ∧ (T/2 ≤ t → 0 ≤ d))
    {t : ℝ} (ht : t ∈ Icc 0 T) : q t ≤ 4*k^2 / (a^2 + 4*k^2) := by
  obtain ⟨u, hu, hu'⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hq
  have hT := hu.1.trans hu.2
  have hm := left_mem_Icc.mpr hT
  have hp : 0 ≤ q u := h₀.symm.le.trans (hu' hm)
  have hn (x : ℝ) (hx : x ∈ Icc 0 T) : 0 ≤ q x := by
    nlinarith [hb x hx, sq_nonneg (y x), sq_nonneg (q x)]
  let F (u : ℝ) := w u * q u - k * y u
  have hc : ContinuousOn F (Icc 0 T) := (hw.mul hq).sub (continuousOn_const.mul hy)
  have hfirst (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ T/2) : F x ≤ 0 := by
    have hxT : x ≤ T := by linarith
    have he : F 0 = 0 := by simp [F, h₀, hy₀]
    rw [← he]
    apply decreases hx (hc.mono (Icc_subset_Icc_right hxT))
    intro z hz
    have hzT : z ∈ Ioo 0 T := ⟨hz.1, hz.2.trans_le hxT⟩
    obtain ⟨d, _, hf, hl, _⟩ := hd z hzT
    exact ⟨_, hf, mul_nonpos_of_nonpos_of_nonneg (hl (hz.2.le.trans hx'))
      (hn z (Ioo_subset_Icc_self hzT))⟩
  have hkey : a * q u ≤ k * y u := by
    rcases le_total u (T/2) with he | he
    · have h := hfirst u hu.1 he
      exact (mul_le_mul_of_nonneg_right (hmin u hu) hp).trans (sub_nonpos.mp h)
    have hh : T/2 ∈ Icc 0 T := ⟨by linarith, by linarith⟩
    have h₁ := hfirst (T/2) hh.1 le_rfl
    have h₂ : F u - w u * q u ≤ F (T/2) - w (T/2) * q u := by
      refine decreases he ((hc.sub (hw.mul continuousOn_const)).mono
        (Icc_subset_Icc hh.1 hu.2)) ?_
      intro z hz
      have hzT : z ∈ Ioo 0 T := ⟨hh.1.trans_lt hz.1, hz.2.trans_le hu.2⟩
      obtain ⟨d, hw', hf, _, hr⟩ := hd z hzT
      exact ⟨_, hf.sub (hw'.mul_const (q u)),
        sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hu' (Ioo_subset_Icc_self hzT)) (hr hz.1.le))⟩
    have h₃ := mul_le_mul_of_nonneg_right (hmin _ hh) hp
    unfold F at h₁ h₂
    linarith only [h₁, h₂, h₃]
  apply (hu' ht).trans
  rcases hp.eq_or_lt with he | he
  · rw [← he]
    positivity
  apply (le_div_iff₀ (by positivity : 0 < a^2 + 4*k^2)).mpr
  apply le_of_mul_le_mul_left _ he
  have hs := pow_le_pow_left₀ (mul_nonneg ha.le hp) hkey 2
  nlinarith only [hs, mul_le_mul_of_nonneg_left (hb u hu) (sq_nonneg k)]

/-- The ordered two-coordinate trajectory stays normalized. -/
theorem reduced_normalized (hN : 1 < N) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {t : ℝ} (ht : 0 ≤ t) : Normalized (reducedRun N σ t) := by
  obtain ⟨hv, h₀⟩ := reduced_solves N hσ t
  exact hv.normalized (fun u _ => block_hermitian N (σ u))
    (h₀.symm ▸ start_normalized hN) (right_mem_Icc.mpr ht)

/-- A clock whose inverse angular rate relative to the gap first decreases
and then increases keeps the population of the upper level small. All
hypotheses are on the timing law and the positive auxiliary weight. -/
theorem leakage_bound (hN : 1 < N) {σ w : ℝ → ℝ} {a k T t : ℝ}
    (hσ : Continuous σ) (h₀ : σ 0 = 0) (ha : 0 < a)
    (hw : ContinuousOn w (Icc 0 T)) (hmin : ∀ u ∈ Icc 0 T, a ≤ w u)
    (hd : ∀ u ∈ Ioo 0 T, ∃ d e,
      HasDerivAt σ d u ∧ HasDerivAt w e u ∧
      w u * (turnFactor N * d / gap N (σ u)^3) = k ∧
      (u ≤ T/2 → e ≤ 0) ∧ (T/2 ≤ u → 0 ≤ e))
    (ht : t ∈ Icc 0 T) :
    leakage N (σ t) (reducedRun N σ t) ≤ 4*k^2 / (a^2 + 4*k^2) := by
  let v := reducedRun N σ
  obtain ⟨hv, hi⟩ := reduced_solves N hσ T
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hc : ContinuousOn v (Icc 0 T) := hv.continuous
  have hq : ContinuousOn (fun u => leakage N (σ u) (v u)) (Icc 0 T) := by
    have hg (u) : gap N (σ u) ≠ 0 := (Real.sqrt_pos.mpr (gapSq_pos hn)).ne'
    unfold leakage
    apply ContinuousOn.div_const
    apply ContinuousOn.sub continuousOn_const
    refine ContinuousOn.div ?_ ?_ (fun u _ => hg u)
    · unfold fieldZ fieldX coherence imbalance
      fun_prop
    · unfold gap gapSq
      fun_prop
  have hy : ContinuousOn (fun u => transverse (v u)) (Icc 0 T) := by
    unfold transverse
    fun_prop
  refine maximum_inequality (k := k) ha hq hy hw ?_ ?_ hmin ?_ ?_ ht
  · rw [h₀, show v 0 = start N from hi, leakage_start hN]
  · rw [show v 0 = start N from hi, transverse_start]
  · intro u hu
    exact transverse_bound hn (reduced_normalized hN hσ hu.1) _
  · intro u hu
    obtain ⟨d, e, hσ', hw', he, hl, hr⟩ := hd u hu
    have hq' := leakage_rate hn hσ' hv hu
    have hy' := (coordinate_motion hv hu).2.1
    refine ⟨e, hw', ?_, hl, hr⟩
    have h := (hw'.mul hq').sub (hy'.const_mul k)
    rw [← mul_assoc (w u), he, add_sub_cancel_right] at h
    exact h

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
