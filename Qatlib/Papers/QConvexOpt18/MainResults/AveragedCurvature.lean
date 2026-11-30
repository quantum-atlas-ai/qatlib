/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Average curvature of a centered finite difference

[VanApeldoornEtAl2019ConvexOracles], Lemma 11, in
[arXiv:1809.00643v4](https://arxiv.org/abs/1809.00643v4).
Averaging on a coordinate line cancels the contribution of the interior.
The remaining intervals have length equal to the step size, and their
integrands are bounded by the Lipschitz constant times the step size.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Qatlib.Papers.QConvexOpt18

/-- The integral of the unscaled centered second difference on an interval of a
coordinate line is bounded by twice the Lipschitz constant times the squared step. -/
theorem integral_second_difference_le (f : ℝ → ℝ) {L : NNReal} {a b h : ℝ}
    (hab : a ≤ b) (hh : 0 ≤ h)
    (hf : LipschitzOnWith L f (Icc (a - h) (b + h))) :
    (∫ x in a..b, (f (x + h) - 2 * f x + f (x - h))) ≤ 2 * (L : ℝ) * h ^ 2 := by
  let g : ℝ → ℝ := fun x => f x - f (x - h)
  have hx (x : ℝ) (hm : x ∈ Icc a (b + h)) : x ∈ Icc (a - h) (b + h) :=
    ⟨by linarith [hm.1], hm.2⟩
  have hshift (x : ℝ) (hm : x ∈ Icc a (b + h)) :
      x - h ∈ Icc (a - h) (b + h) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hg : ContinuousOn g (Icc a (b + h)) :=
    (hf.continuousOn.mono hx).sub
      (hf.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hshift)
  have hi {s t : ℝ} (hst : s ≤ t) (hs : a ≤ s) (ht : t ≤ b + h) :
      IntervalIntegrable g volume s t :=
    (hg.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
  have hnorm (x : ℝ) (hm : x ∈ Icc a (b + h)) : ‖g x‖ ≤ (L : ℝ) * h := by
    have hl := hf.dist_le_mul x (hx x hm) (x - h) (hshift x hm)
    rw [Real.dist_eq, Real.dist_eq, show x - (x - h) = h by ring, abs_of_nonneg hh] at hl
    simpa [g, Real.norm_eq_abs] using hl
  have hbound {s : ℝ} (hs : a ≤ s) (ht : s + h ≤ b + h) :
      |∫ x in s..(s + h), g x| ≤ (L : ℝ) * h ^ 2 := by
    rw [← Real.norm_eq_abs]
    have hsh : s ≤ s + h := by linarith
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := g) (a := s) (b := s + h) (C := (L : ℝ) * h) (by
        intro x hxmem
        rw [uIoc_of_le hsh] at hxmem
        exact hnorm x ⟨hs.trans hxmem.1.le, hxmem.2.trans ht⟩)
    rw [show s + h - s = h by ring, abs_of_nonneg hh] at H
    simpa [pow_two, mul_assoc] using H
  have hleft := intervalIntegral.integral_add_adjacent_intervals
    (hi hab le_rfl (by linarith)) (hi (by linarith : b ≤ b + h) hab le_rfl)
  have hright := intervalIntegral.integral_add_adjacent_intervals
    (hi (by linarith : a ≤ a + h) le_rfl (by linarith))
    (hi (by linarith : a + h ≤ b + h) (by linarith) le_rfl)
  have htranslate : IntervalIntegrable (fun x => g (x + h)) volume a b := by
    simpa only [add_sub_cancel_right] using
      (hi (by linarith : a + h ≤ b + h) (by linarith) le_rfl).comp_add_right h
  calc
    _ = (∫ x in a..b, g (x + h) - g x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [g, add_sub_cancel_right]
      ring
    _ = (∫ x in b..(b + h), g x) - ∫ x in a..(a + h), g x := by
      rw [intervalIntegral.integral_sub htranslate (hi hab le_rfl (by linarith)),
        intervalIntegral.integral_comp_add_right]
      linarith
    _ ≤ _ := by
      have hb := (le_abs_self _).trans (hbound hab le_rfl)
      have ha := (neg_le_abs _).trans (hbound le_rfl (by linarith))
      linarith

/-- The mean centered finite-difference Laplacian on a coordinate line through a
radius-`r` box is at most `L / r`, the per-coordinate bound in Lemma 11. -/
theorem average_line_laplacian_le (f : ℝ → ℝ) {L : NNReal} {c r h : ℝ}
    (hr : 0 < r) (hh : 0 < h)
    (hf : LipschitzOnWith L f (Icc (c - r - h) (c + r + h))) :
    ((∫ x in (c - r)..(c + r), (f (x + h) - 2 * f x + f (x - h)) / h ^ 2) /
      (2 * r)) ≤ (L : ℝ) / r := by
  rw [intervalIntegral.integral_div]
  have hb := integral_second_difference_le f (by linarith : c - r ≤ c + r) hh.le hf
  have hn : (∫ x in (c - r)..(c + r), (f (x + h) - 2 * f x + f (x - h))) / h ^ 2 ≤
      2 * (L : ℝ) := (div_le_iff₀ (sq_pos_of_pos hh)).2 hb
  calc
    _ ≤ (2 * (L : ℝ)) / (2 * r) := div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by ring

/-- The centered second difference in a single coordinate, divided by the
square of the step size. -/
noncomputable def coordinateLaplacian {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (h : ℝ) (i : Fin n) (z : Fin n → ℝ) : ℝ :=
  (f (Function.update z i (z i + h)) - 2 * f z +
    f (Function.update z i (z i - h))) / h ^ 2

/-- Along a line obtained by fixing the other coordinates, the coordinate
distance in the sup metric is at most the distance between the line parameters. -/
private theorem lipschitz_insertNth {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) :
    LipschitzWith 1 (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp
  · simp [dist_nonneg]

/-- The coordinate stencil on a fiber agrees with the ordinary scalar stencil. -/
private theorem coordinateLaplacian_insertNth {n : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1)) (t h : ℝ) (y : Fin n → ℝ) :
    coordinateLaplacian f h i (i.insertNth t y) =
      (f (i.insertNth (t + h) y) - 2 * f (i.insertNth t y) +
        f (i.insertNth (t - h) y)) / h ^ 2 := by
  simp [coordinateLaplacian, Fin.update_insertNth]

/-- With the sup metric, the average finite-difference Laplacian on a box is
at most the dimension times `L / r`. This is the continuous estimate in
Lemma 11 for globally Lipschitz objectives. The cancellation does not require
convexity or an upper bound on the step size. -/
theorem average_box_laplacian_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) {L : NNReal}
    (hf : LipschitzWith L f) (c : Fin n → ℝ) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    (∫ z in (Set.univ.pi fun i => Ioc (c i - r) (c i + r)),
      ∑ i, coordinateLaplacian f h i z) / (2 * r) ^ n ≤ (n : ℝ) * L / r := by
  cases n with
  | zero => simp
  | succ n =>
    let μ (i : Fin (n + 1)) : Measure ℝ := volume.restrict (Ioc (c i - r) (c i + r))
    have hμ : Measure.pi μ =
        volume.restrict (Set.univ.pi fun i => Ioc (c i - r) (c i + r)) :=
      (Measure.restrict_pi_pi _ _).symm
    rw [← hμ]
    have hInt (i : Fin (n + 1)) : Integrable (coordinateLaplacian f h i) (Measure.pi μ) := by
      rw [hμ]
      have hPlus : Continuous (fun z : Fin (n + 1) → ℝ => Function.update z i (z i + h)) := by
        apply continuous_pi
        intro j
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self, Pi.add_def] using
            (continuous_apply (A := fun _ : Fin (n + 1) => ℝ) i).add
              (continuous_const : Continuous (fun _ : Fin (n + 1) → ℝ => h))
        · simpa only [Function.update_of_ne hj] using (continuous_apply j (A := fun _ => ℝ))
      have hMinus : Continuous (fun z : Fin (n + 1) → ℝ => Function.update z i (z i - h)) := by
        apply continuous_pi
        intro j
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self, Pi.sub_def] using
            (continuous_apply (A := fun _ : Fin (n + 1) => ℝ) i).sub
              (continuous_const : Continuous (fun _ : Fin (n + 1) → ℝ => h))
        · simpa only [Function.update_of_ne hj] using (continuous_apply j (A := fun _ => ℝ))
      have hc : Continuous (coordinateLaplacian f h i) :=
        (((hf.continuous.comp hPlus).sub (continuous_const.mul hf.continuous)).add
          (hf.continuous.comp hMinus)).div_const _
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set (fun z hz i hi =>
          Ioc_subset_Icc_self (hz i hi))
    have hCoord (i : Fin (n + 1)) :
        (∫ z, coordinateLaplacian f h i z ∂Measure.pi μ) ≤ (2 * (L : ℝ)) * (2 * r) ^ n := by
      let ν : Measure (Fin n → ℝ) := Measure.pi fun j => μ (i.succAbove j)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
      have he : MeasurePreserving e.symm ((μ i).prod ν) (Measure.pi μ) :=
        (measurePreserving_piFinSuccAbove μ i).symm e
      have hProd : Integrable (fun p => coordinateLaplacian f h i (e.symm p)) ((μ i).prod ν) :=
        (he.integrable_comp_of_integrable (hInt i))
      rw [← he.integral_comp e.symm.measurableEmbedding, integral_prod_symm _ hProd]
      have hInner (y : Fin n → ℝ) :
          (∫ t, coordinateLaplacian f h i (e.symm (t, y)) ∂μ i) ≤ 2 * (L : ℝ) := by
        have hfLine : LipschitzWith L (fun t : ℝ => f (i.insertNth t y)) := by
          simpa only [mul_one, Function.comp_def] using hf.comp (lipschitz_insertNth i y)
        have hDiff := integral_second_difference_le (fun t => f (i.insertNth t y))
          (by linarith : c i - r ≤ c i + r) hh.le hfLine.lipschitzOnWith
        rw [show (∫ t, coordinateLaplacian f h i (e.symm (t, y)) ∂μ i) =
            ∫ t in (c i - r)..(c i + r),
              coordinateLaplacian f h i (i.insertNth t y) by
          rw [intervalIntegral.integral_of_le (by linarith)]
          rfl]
        simp_rw [coordinateLaplacian_insertNth, intervalIntegral.integral_div]
        exact (div_le_iff₀ (sq_pos_of_pos hh)).2 hDiff
      have hMass : ν Set.univ = ENNReal.ofReal (2 * r) ^ n := by
        change Measure.pi (fun j => μ (i.succAbove j)) Set.univ = _
        rw [Measure.pi_univ]
        simp [μ, Real.volume_Ioc, show ∀ x : ℝ, x + r - (x - r) = 2 * r by intro; ring]
      calc
        _ ≤ ∫ _y, (2 * (L : ℝ)) ∂ν :=
          integral_mono hProd.swap.integral_prod_left (integrable_const _) hInner
        _ = _ := by
          rw [integral_const, Measure.real, hMass, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
    rw [integral_finsetSum _ (fun i _ => hInt i)]
    apply (div_le_iff₀ (by positivity : 0 < (2 * r) ^ (n + 1))).2
    calc
      _ ≤ ∑ _i : Fin (n + 1), (2 * (L : ℝ)) * (2 * r) ^ n :=
        Finset.sum_le_sum fun i _ => hCoord i
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
        field_simp

/-- The box-average bound only uses the objective on the box enlarged by one
stencil step. A Lipschitz extension agrees at every stencil evaluation point. -/
theorem average_box_laplacian_le_of_lipschitzOn {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    {L : NNReal} (c : Fin n → ℝ) {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hf : LipschitzOnWith L f
      (Set.univ.pi fun i => Icc (c i - (r + h)) (c i + (r + h)))) :
    (∫ z in (Set.univ.pi fun i => Ioc (c i - r) (c i + r)),
      ∑ i, coordinateLaplacian f h i z) / (2 * r) ^ n ≤ (n : ℝ) * L / r := by
  obtain ⟨g, hg, hagree⟩ := hf.extend_real
  have hIntegral :
      (∫ z in (Set.univ.pi fun i => Ioc (c i - r) (c i + r)),
        ∑ i, coordinateLaplacian f h i z) =
      ∫ z in (Set.univ.pi fun i => Ioc (c i - r) (c i + r)),
        ∑ i, coordinateLaplacian g h i z := by
    apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    intro z hz
    have hzWide : z ∈ Set.univ.pi fun i => Icc (c i - (r + h)) (c i + (r + h)) := by
      intro i hi
      have H := hz i hi
      exact ⟨by linarith [H.1], by linarith [H.2]⟩
    have hUpdate (i : Fin n) (u : ℝ) (hlo : -h ≤ u) (hhi : u ≤ h) :
        Function.update z i (z i + u) ∈
          Set.univ.pi fun j => Icc (c j - (r + h)) (c j + (r + h)) := by
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [Function.update_self]
        have H := hz i hj
        exact ⟨by linarith [H.1], by linarith [H.2]⟩
      · rw [Function.update_of_ne hji]
        exact hzWide j hj
    apply Finset.sum_congr rfl
    intro i _
    unfold coordinateLaplacian
    rw [hagree (hUpdate i h (by linarith) le_rfl), hagree hzWide, sub_eq_add_neg (z i) h,
      hagree (hUpdate i (-h) le_rfl (by linarith))]
  rw [hIntegral]
  exact average_box_laplacian_le g hg c hr hh

end Qatlib.Papers.QConvexOpt18
