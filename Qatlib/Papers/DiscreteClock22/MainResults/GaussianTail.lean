/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.GaussianMove
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential tails on the cyclic clock grid

The clock window in [DiscreteClock22], Lemma 7 discards grid points far
from the center. On either side of the center the Gaussian tail admits
a geometric majorant. The normalization bound cancels the inverse grid
spacing in the geometric sum.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ}

private theorem gauss_line_sum (S : Finset (ZMod N)) (f : ZMod N → ℕ)
    (hf : Set.InjOn f ↑S) (hfN : ∀ j ∈ S, f j ≤ N) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (∑ j ∈ S, q ^ f j) ≤ (1 - q)⁻¹ := by
  rw [← Finset.sum_image hf]
  have hsub : S.image f ⊆ Finset.range (N + 1) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hfN j hj))
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg hq₀ i)).trans
  have hgeom := geom_sum_mul_neg q (N + 1)
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (sub_pos.mpr hq₁)).mpr
  linarith [pow_nonneg hq₀ (N + 1)]

variable [NeZero N]

/-- Any set of points at least `r` grid steps from the center has
exponentially small probability mass. The bound is uniform in the size
of the clock register and the resolved grid spacing. -/
theorem gauss_tail (c : ZMod N) (S : Finset (ZMod N)) (r : ℕ)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ (N : ℝ))
    (hout : ∀ j ∈ S, r ≤ min (j - c).val (N - (j - c).val)) :
    (∑ j ∈ S, Complex.normSq (gaussState δ σ c j)) ≤
      6 * Real.exp (9 / 4) * Real.exp (-2 * ((δ / σ) * r) ^ 2) := by
  let h := δ / σ
  let q := Real.exp (-h)
  let e := Real.exp (-2 * (h * (r : ℝ)) ^ 2)
  have hh : 0 < h := div_pos hδ hσ
  have hh' : h ≤ 1 / 2 := by
    have hw := (le_div_iff₀ hδ).mp hlo
    change δ / σ ≤ 1 / 2
    exact (div_le_iff₀ hσ).mpr (by linarith : δ ≤ 1 / 2 * σ)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hnorm : (Real.sqrt ((gaussMass δ σ c)⁻¹)) ^ 2 ≤ (2 * Real.exp 2) * h := by
    have hn := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr
      (gauss_norm c hδ hσ hlo hhi)
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.exp 2),
      Real.sq_sqrt hh.le] at hn
    exact hn
  let f (j : ZMod N) := (j - c).val - r
  let g (j : ZMod N) := N - (j - c).val - r
  have hf : Set.InjOn f ↑S := by
    intro i hi j hj hij
    have hi' := (hout i hi).trans (min_le_left _ _)
    have hj' := (hout j hj).trans (min_le_left _ _)
    apply (Equiv.subRight c).injective
    apply ZMod.val_injective N
    change (i - c).val = (j - c).val
    change (i - c).val - r = (j - c).val - r at hij
    omega
  have hg : Set.InjOn g ↑S := by
    intro i hi j hj hij
    have hi' := (hout i hi).trans (min_le_right _ _)
    have hj' := (hout j hj).trans (min_le_right _ _)
    apply (Equiv.subRight c).injective
    apply ZMod.val_injective N
    change (i - c).val = (j - c).val
    change N - (i - c).val - r = N - (j - c).val - r at hij
    have hiN := ZMod.val_lt (i - c)
    have hjN := ZMod.val_lt (j - c)
    omega
  have hfN (j : ZMod N) : f j ≤ N :=
    (Nat.sub_le (j - c).val r).trans (ZMod.val_lt (j - c)).le
  have hfSum := gauss_line_sum S f hf (fun j _ => hfN j) hq₀ hq₁
  have hgSum := gauss_line_sum S g hg (fun j _ => by
    exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)) hq₀ hq₁
  let C := (2 * Real.exp 2) * h * e * Real.exp (1 / 4)
  have hmajor (j : ZMod N) (hj : j ∈ S) :
      Complex.normSq (gaussState δ σ c j) ≤ C * (q ^ f j + q ^ g j) := by
    let m := min (j - c).val (N - (j - c).val)
    have hm : r ≤ m := hout j hj
    have hx : h * (r : ℝ) ≤ h * (m : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hh.le
    have hexp : Real.exp (-2 * (h * (m : ℝ)) ^ 2) ≤
        e * Real.exp (1 / 4) * q ^ (m - r) := by
      rw [show q = Real.exp (-h) from rfl, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub hm]
      nlinarith [sq_nonneg (h * ((m : ℝ) - r) - 1 / 2),
        mul_nonneg (mul_nonneg hh.le (Nat.cast_nonneg r)) (sub_nonneg.mpr hx)]
    have hgeom : q ^ (m - r) ≤ q ^ f j + q ^ g j := by
      dsimp [m, f, g]
      rcases le_total (j - c).val (N - (j - c).val) with hl | hr
      · rw [min_eq_left hl]
        exact le_add_of_nonneg_right (pow_nonneg hq₀ _)
      · rw [min_eq_right hr]
        exact le_add_of_nonneg_left (pow_nonneg hq₀ _)
    have hsq : Complex.normSq (gaussState δ σ c j) =
        (Real.sqrt ((gaussMass δ σ c)⁻¹)) ^ 2 * Real.exp (-2 * (h * (m : ℝ)) ^ 2) := by
      simp only [gaussState, Complex.normSq_ofReal, ← pow_two, mul_pow, gaussAmp]
      rw [← Real.exp_nat_mul]
      congr 1
      congr 1
      dsimp [h, m]
      ring
    rw [hsq]
    calc
      _ ≤ ((2 * Real.exp 2) * h) * (e * Real.exp (1 / 4) * q ^ (m - r)) :=
        mul_le_mul hnorm hexp (Real.exp_pos _).le (by positivity)
      _ = C * q ^ (m - r) := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (by dsimp [C]; positivity)
  have hquot : h * (1 - q)⁻¹ ≤ 1 + h := by
    have hq : 1 + h ≤ Real.exp h := by simpa only [add_comm h 1] using Real.add_one_le_exp h
    have hq' : (1 + h) * q ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hq hq₀
      simpa [q, ← Real.exp_add] using hm
    rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr hq₁)]
    nlinarith
  calc
    _ ≤ ∑ j ∈ S, C * (q ^ f j + q ^ g j) := Finset.sum_le_sum hmajor
    _ ≤ C * (2 * (1 - q)⁻¹) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hfSum hgSum) (by dsimp [C]; positivity)
    _ = (4 * Real.exp (9 / 4) * e) * (h * (1 - q)⁻¹) := by
      dsimp [C]
      rw [show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, Real.exp_add]
      ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (hquot.trans (by linarith : 1 + h ≤ 3 / 2))
        (by positivity))
      dsimp [h, e]
      ring_nf
      exact le_rfl

end Qatlib.Papers.DiscreteClock22.MainResults
