/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Level.Rows
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.Affine
public import Qatlib.Papers.Influence26.InfluenceBound.DetBij.Bijection
public import Qatlib.Papers.Influence26.InfluenceBound.DetLow.Main

/-!
# Individual rows, coordinate scaling, and determinant witnesses

[Turturean2026], Lemmas 2.4 and 3.8, Theorem 3.1, and Remark 7.12.
The threshold construction only needs a row at the point under consideration.
The determinant conclusion holds for every monomial of minimal total degree.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

open Finset

/-- The thresholded Boolean function has a row at the point wherever the supplied real
row bounds all changes from that point and the level differs from its value. -/
theorem threshold_row_of_pointwise_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hr : ∀ S : Finset ι, |f x - f (flipSet x S)| ≤ ∑ i ∈ S, a i)
    {t : ℝ} (ht : f x ≠ t) : IsRow (Level.lev f t) x (fun i => a i / |f x - t|) := by
  have hpos := abs_pos.mpr (sub_ne_zero.mpr ht)
  refine ⟨fun i => div_nonneg (ha i) hpos.le, fun S hs => ?_⟩
  rw [← Finset.sum_div, le_div_iff₀ hpos, one_mul]
  exact (Level.abs_sub_le_of_lev_ne hs).trans (hr S)

/-- Positive scaling multiplies each mean absolute coordinate increment by the scale. -/
theorem mean_abs_incr_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ)
    (j : ι) {c : ℝ} (hc : 0 ≤ c) :
    meanAbsIncr (fun x => c * f x) j = c * meanAbsIncr f j := by
  simp only [meanAbsIncr, ← mul_sub, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_div_assoc]

/-- Scaling both the row budget and the values multiplies each side of the squared
mean-increment inequality by the same sixth power. -/
theorem mean_increment_scales {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ)
    (j : ι) (K : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    variance (fun x => c * f x) ^ 3 = c ^ 6 * variance f ^ 3 ∧
      36 * (c * K) ^ 4 * meanAbsIncr (fun x => c * f x) j ^ 2 =
        c ^ 6 * (36 * K ^ 4 * meanAbsIncr f j ^ 2) := by
  have h := Bridge.variance_affine 0 c f
  simp only [zero_add] at h
  rw [h, mean_abs_incr_scale f j hc]
  constructor <;> ring

/-- Every admissible choice of wings has a simultaneous boundary-respecting bijection,
using the proved determinant lemmas for the agreement matrix. -/
theorem exists_boundary_bijection {ι : Type} [Fintype ι] [DecidableEq ι] (g : Cube ι → Bool)
    (A : Cube ι → Finset ι) (hA : ∀ x : Ones g, IsWing g x.1 (A x.1)) :
    ∃ τ : Equiv.Perm (Ones g), (∀ x : Ones g, A x.1 ⊆ diffSet x.1 (τ x).1) ∧
      ∀ j, (univ.filter fun x : Ones g => (τ x).1 j = x.1 j).card ≤ bdry g j :=
  DetBij.exists_bijection DetLow.lowestUnit DetLow.lowestBound g A hA

/-- The modified agreement matrix has nonzero determinant and every lowest monomial meets
all coordinate boundary bounds. -/
theorem lowest_modified_agreement {ι : Type} [Fintype ι] [DecidableEq ι] (g : Cube ι → Bool)
    (A : Cube ι → Finset ι) (hA : ∀ x : Ones g, IsWing g x.1 (A x.1)) :
    (DetBij.Qmat g A).det ≠ 0 ∧
      ∀ m, IsLowest (DetBij.Qmat g A).det m → ∀ j, m j ≤ bdry g j := by
  have hdet := DetBij.det_Pmat_mul_det_agMatrix g A hA
  obtain ⟨hn, hb⟩ := DetLow.lowestBound ι g
  have hP : (DetBij.Pmat g A).det ≠ 0 := by
    intro hz
    have h := DetBij.constantCoeff_det_Pmat g A
    rw [hz, map_zero] at h
    exact zero_ne_one h
  constructor
  · intro hz
    rw [hz, mul_zero] at hdet
    exact mul_ne_zero hP hn hdet
  · intro m hm
    have h := (DetLow.lowestUnit ι _ _ (DetBij.constantCoeff_det_Umat g A) m).mpr hm
    rw [← hdet] at h
    exact hb m ((DetLow.lowestUnit ι _ _ (DetBij.constantCoeff_det_Pmat g A) m).mp h)

/-- On Boolean data the sensitive-block row condition is exactly the row condition
for the real-valued indicator, including nonsensitive blocks. -/
theorem boolean_row_iff_real_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Cube ι → Bool) (x : Cube ι) (a : ι → ℝ) :
    IsRow g x a ↔ (∀ j, 0 ≤ a j) ∧ ∀ S : Finset ι,
      |(if g x then (1 : ℝ) else 0) - (if g (flipSet x S) then 1 else 0)| ≤ ∑ j ∈ S, a j := by
  constructor
  · rintro ⟨hn,hr⟩
    refine ⟨hn, fun S => ?_⟩
    by_cases h : g (flipSet x S) = g x
    · simpa only [h, sub_self, abs_zero] using Finset.sum_nonneg (s := S) (fun j _ => hn j)
    · have v := hr S h
      cases e : g x <;> cases b : g (flipSet x S) <;> simp_all
  · rintro ⟨hn,hr⟩
    refine ⟨hn, fun S h => ?_⟩
    have v := hr S
    cases e : g x <;> cases b : g (flipSet x S) <;> simp_all

/-- The largest change from the current vertex, assigned to each coordinate, is a
valid row for every real response (including the zero-dimensional cube). -/
theorem largest_change_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) :
    let M := Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Cube ι)).Nonempty)
      (fun z => |f x - f z|)
    0 ≤ M ∧ ∀ y, |f x - f y| ≤ ∑ _i ∈ diffSet x y, M := by
  classical
  dsimp only
  let M := Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Cube ι)).Nonempty)
    (fun z => |f x - f z|)
  have leM (y : Cube ι) : |f x - f y| ≤ M :=
    Finset.le_sup' (fun z => |f x - f z|) (Finset.mem_univ y)
  have hM : 0 ≤ M := (abs_nonneg _).trans (leM x)
  refine ⟨hM, fun y => ?_⟩
  by_cases h : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact Finset.sum_nonneg (fun _ _ => hM)
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    exact (leM y).trans (Finset.single_le_sum (f := fun _ : ι => M)
      (fun _ _ => hM) (mem_diffSet.mpr hi))

/-- Scaling both a real response and its row by a nonnegative factor preserves every
pointwise block inequality. -/
theorem scaled_real_row {ι : Type*} [DecidableEq ι] (f : Cube ι → ℝ) (x : Cube ι) (a : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hr : ∀ S : Finset ι, |f x - f (flipSet x S)| ≤ ∑ j ∈ S, a j)
    {c : ℝ} (hc : 0 ≤ c) : (∀ j, 0 ≤ c * a j) ∧ ∀ S : Finset ι,
      |c * f x - c * f (flipSet x S)| ≤ ∑ j ∈ S, c * a j := by
  refine ⟨fun j => mul_nonneg hc (ha j), fun S => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hr S) hc

/-- Every accepting vertex admits the empty wing and every subset of a wing remains a wing. -/
theorem wing_downward_closed {ι : Type*} [DecidableEq ι] (g : Cube ι → Bool) (x : Cube ι)
    (hx : g x = true) :
    IsWing g x ∅ ∧ ∀ A B : Finset ι, B ⊆ A → IsWing g x A → IsWing g x B := by
  constructor
  · intro S hs
    rw [Finset.subset_empty.mp hs, flipSet_empty]
    exact hx
  · exact fun _ _ hs hw S hS => hw S (hS.trans hs)

/-- Integral indicator rows are precisely certificate sets: agreement with x on all
certified coordinates forces the same Boolean output. -/
theorem indicator_row_iff_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Cube ι → Bool) (x : Cube ι) (C : Finset ι) :
    IsRow g x (fun j => if j ∈ C then 1 else 0) ↔
      ∀ y, (∀ j ∈ C, y j = x j) → g y = g x := by
  constructor
  · intro h y hy
    by_contra hne
    have row := h.2 (diffSet x y) (by simpa only [flipSet_diffSet] using hne)
    have hz (i : ι) (hi : i ∈ diffSet x y) : i ∉ C :=
      fun hc => (mem_diffSet.mp hi) (hy i hc).symm
    rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (hz i hi))] at row
    norm_num at row
  · intro cert
    refine ⟨fun j => by by_cases hj : j ∈ C <;> simp [hj], fun S hs => ?_⟩
    obtain ⟨i, hi, hc⟩ : ∃ i ∈ S, i ∈ C := by
      by_contra! hn
      exact hs (cert (flipSet x S) (fun j hj => by
        have nh : j ∉ S := fun h => hn j h hj
        simp [flipSet, nh]))
    simpa only [ite_eq_left hc] using
      (Finset.single_le_sum (f := fun j => if j ∈ C then (1 : ℝ) else 0)
        (fun j _ => by by_cases hj : j ∈ C <;> simp [hj]) hi)

/-- Halving the row changes the full-difference convention into the fractional
certificate convention that charges half of every change of the response. -/
theorem half_row_iff {ι : Type*} [DecidableEq ι] (f : Cube ι → ℝ) (x : Cube ι) (a : ι → ℝ) :
    ((∀ j, 0 ≤ a j) ∧ ∀ S : Finset ι, |f x - f (flipSet x S)| ≤ ∑ j ∈ S, a j) ↔
    ((∀ j, 0 ≤ a j / 2) ∧ ∀ S : Finset ι,
      |f x - f (flipSet x S)| / 2 ≤ ∑ j ∈ S, a j / 2) := by
  simp only [← Finset.sum_div, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    le_div_iff₀ (by norm_num : (0:ℝ) < 2), zero_mul]

end Qatlib.Papers.Influence26.InfluenceBound
