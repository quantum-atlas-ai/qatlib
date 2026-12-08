/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.ChebyshevRows
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The sharp variance exponent at degree one

[Turturean2026], §9.2. Fourier degree one supplies the affine representation, and the
normalized sum of signs tests any candidate universal variance exponent.
-/
@[expose] public section

namespace Qatlib.Papers.Influence26.Sharpness
open scoped BigOperators Topology
open Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Retaining the empty set and singleton Fourier coefficients yields an affine representation. -/
theorem exists_affine_of_degree_one (f : InfluenceBound.Cube ι → ℝ)
    (hf : InfluenceBound.HasDegreeLE f 1) :
    ∃ (a : ι → ℝ) (b : ℝ), f = fun x => b + signSum a x := by
  classical
  obtain ⟨c, hc, hex⟩ := hf
  refine ⟨fun i => c {i}, c ∅, ?_⟩
  funext x
  let s : Finset (Finset ι) := Finset.univ.image (fun i : ι => ({i} : Finset ι))
  have h0 : (∅ : Finset ι) ∉ s := by simp [s]
  have hcut :
      (∑ S, c S * InfluenceBound.chi S x) =
        ∑ S ∈ insert ∅ s, c S * InfluenceBound.chi S x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    have hne : S ≠ ∅ := by rintro rfl; exact hS (Finset.mem_insert_self _ _)
    have hcard : 1 < S.card := by
      by_contra! hle
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
      apply hS
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp [hc S hcard]
  rw [hex, hcut, Finset.sum_insert h0, InfluenceBound.Bridge.chi_empty, mul_one]
  congr 1
  dsimp only [s]
  rw [Finset.sum_image]
  · simp [signSum, InfluenceBound.Bridge.dict_eq_chi]
  · intro i _ j _ hij
    exact Finset.singleton_injective hij

/-- Every bounded real cube function of degree at most one satisfies the variance-squared bound. -/
theorem degree_one_has_influential_coordinate [Nonempty ι] (f : InfluenceBound.Cube ι → ℝ)
    (hf : InfluenceBound.HasDegreeLE f 1) (hb : ∀ x, |f x| ≤ 1) :
    ∃ j, InfluenceBound.variance f ^ 2 ≤ InfluenceBound.inflR f j := by
  obtain ⟨a,b,rfl⟩ := exists_affine_of_degree_one f hf
  exact affine_has_influential_coordinate a b hb

/-- Each sign in the equal-weight family has mean absolute increment 2/n. -/
theorem averageSign_increment {n : ℕ} (hn : 0 < n) (j : Fin n) :
    InfluenceBound.meanAbsIncr (averageSign n) j = 2/(n : ℝ) := by
  have hx (x : InfluenceBound.Cube (Fin n)) :
      |averageSign n x - averageSign n (InfluenceBound.flipSet x {j})| = 2/(n:ℝ) := by
    rw [averageSign, signSum_sub_flip, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*((1:ℝ)/n))]
    have hab : |InfluenceBound.Bridge.dict j x| = 1 := by
      cases h : x j <;> simp [InfluenceBound.Bridge.dict, h]
    rw [hab, mul_one]; ring
  simp only [InfluenceBound.meanAbsIncr, hx, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, InfluenceBound.Bridge.card_cube]
  field_simp

/-- The total mean absolute increment of the normalized sign sum is exactly two. -/
theorem averageSign_total_increment {n : ℕ} (hn : 0 < n) :
    (∑ j : Fin n, InfluenceBound.meanAbsIncr (averageSign n) j) = 2 := by
  simp only [averageSign_increment hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hne : (n:ℝ) ≠ 0 := by positivity
  field_simp

/-- Any positive universal lower bound c V^α/d^β forces α ≥ 2. -/
theorem degree_one_forces_exponent {c α β : ℝ} (hc : 0 < c)
    (hlaw : ∀ (n d : ℕ), 0 < n → 0 < d → ∀ f : InfluenceBound.Cube (Fin n) → ℝ,
      (∀ x, |f x| ≤ 1) → InfluenceBound.HasDegreeLE f d → ∃ j,
      c * (InfluenceBound.variance f)^α / (d:ℝ)^β ≤ InfluenceBound.inflR f j) :
    2 ≤ α := by
  by_contra! ha
  have hbound : ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ)^(α-2) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    obtain ⟨j,hj⟩ := hlaw n 1 hn (by decide) (averageSign n)
      (averageSign_abs_le_one hn) (signSum_degree _)
    obtain ⟨hv, hi⟩ := equal_weight_affine_sharpness hn j
    have he : (fun x : InfluenceBound.Cube (Fin n) => (0:ℝ) + signSum (fun _ => (1:ℝ)/n) x)
        = averageSign n := by funext; simp [averageSign]
    change InfluenceBound.variance _ = _ at hv
    rw [he] at hv hi
    rw [hv, hi] at hj
    simp only [Nat.cast_one, Real.one_rpow, div_one, one_div,
      Real.inv_rpow hnr.le, inv_pow] at hj
    rw [Real.rpow_sub hnr, Real.rpow_two, le_div_iff₀ (sq_pos_of_pos hnr)]
    have hs : 0 < (n:ℝ)^α := Real.rpow_pos_of_pos hnr α
    have ht := (div_le_div_iff₀ hs (sq_pos_of_pos hnr)).mp
      (show c / (n:ℝ)^α ≤ 1 / (n:ℝ)^2 by simpa only [div_eq_mul_inv, one_mul] using hj)
    simpa using ht
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(α-2)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (show (0:ℝ) < 2-α by linarith)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub] using hh
  exact (not_le_of_gt hc) (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound)

end Qatlib.Papers.Influence26.Sharpness
