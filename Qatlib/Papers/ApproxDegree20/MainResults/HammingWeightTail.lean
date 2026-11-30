/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ApproxDegree20.MainResults.Definitions.PaperMeasures
import Mathlib.InformationTheory.Hamming

@[expose] public section

/-! # Hamming-weight tails of a banded contraction

[AaronsonBenDavidKothariRaoTal2020], Lemmas 13 and 14
([arXiv v1, §4.1](https://arxiv.org/html/2010.12629v1#S4.SS1)).
Truncating the input one bandwidth below a given output threshold leaves
the output tail intact. Summing the squared-mass tails gives the weighted
quadratic bound in Eq. (17). This form is the quadratic form of RᵀXR − X
and also applies to nonsymmetric contractions.
-/

namespace Qatlib.Papers.ApproxDegree20.MainResults

open scoped BigOperators Matrix
open Qatlib.Papers.ApproxDegree20.MainResults.Definitions

variable {J : Type*} [Fintype J]

/-- Squared mass strictly above a threshold in a family of integer levels. -/
noncomputable def upperMass (level : J → ℕ) (threshold : ℕ) (v : J → ℝ) : ℝ :=
  ∑ i, if threshold < level i then (v i) ^ 2 else 0

/-- A contraction with one-sided bandwidth d cannot move tail mass above its shifted input tail. -/
theorem upper_mass_mulVec_le (level : J → ℕ) (d : ℕ) (R : Matrix J J ℝ)
    (hcontract : ∀ v : J → ℝ, (∑ i, (R *ᵥ v) i ^ 2) ≤ ∑ i, v i ^ 2)
    (hband : ∀ i j, level j + d < level i → R i j = 0) (r : ℕ) (v : J → ℝ) :
    upperMass level r (R *ᵥ v) ≤ upperMass (fun j => level j + d) r v := by
  let cut : J → ℝ := fun j => if r < level j + d then v j else 0
  have hentry (i : J) (hi : r < level i) : (R *ᵥ v) i = (R *ᵥ cut) i := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : r < level j + d
    · simp [cut, hj]
    · have hz := hband i j (by omega)
      simp [hz]
  calc
    upperMass level r (R *ᵥ v) = upperMass level r (R *ᵥ cut) := by
      unfold upperMass
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : r < level i
      · simp [hi, hentry i hi]
      · simp [hi]
    _ ≤ ∑ i, (R *ᵥ cut) i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : r < level i
      · simp [hi]
      · simp [hi, sq_nonneg]
    _ ≤ ∑ i, cut i ^ 2 := hcontract cut
    _ = upperMass (fun j => level j + d) r v := by
      unfold upperMass
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : r < level i + d <;> simp [cut, hi]

/-- Summing the upper tails counts each level exactly as many times as its height. -/
private theorem sum_upper_mass (level : J → ℕ) (B : ℕ) (hB : ∀ i, level i ≤ B)
    (v : J → ℝ) :
    (∑ r ∈ Finset.range B, upperMass level r v) = ∑ i, (level i : ℝ) * v i ^ 2 := by
  classical
  simp only [upperMass, Finset.sum_comm (s := Finset.range B)]
  apply Finset.sum_congr rfl
  intro i _
  have hfilter : (Finset.range B).filter (fun r => r < level i) = Finset.range (level i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hr => ⟨hr.trans_le (hB i), hr⟩⟩
  rw [← Finset.sum_filter, hfilter]
  simp [nsmul_eq_mul]

/-- A one-sided banded contraction increases the weighted moment by at most d times the input mass. -/
theorem weighted_mass_mulVec_le (level : J → ℕ) (B d : ℕ) (hB : ∀ i, level i ≤ B)
    (R : Matrix J J ℝ)
    (hcontract : ∀ v : J → ℝ, (∑ i, (R *ᵥ v) i ^ 2) ≤ ∑ i, v i ^ 2)
    (hband : ∀ i j, level j + d < level i → R i j = 0) (v : J → ℝ) :
    (∑ i, (level i : ℝ) * (R *ᵥ v) i ^ 2) ≤ ∑ i, ((level i + d : ℕ) : ℝ) * v i ^ 2 := by
  have hwide (i : J) : level i ≤ B + d := (hB i).trans (Nat.le_add_right _ _)
  have hshift (i : J) : level i + d ≤ B + d := Nat.add_le_add_right (hB i) _
  rw [← sum_upper_mass level (B + d) hwide, ← sum_upper_mass _ (B + d) hshift]
  exact Finset.sum_le_sum fun r _ => upper_mass_mulVec_le level d R hcontract hband r v

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Hamming distance bounds the increase in Hamming weight between two Boolean strings. -/
private theorem weight_le_weight_add_distance (x y : I → Bool) :
    weight x ≤ weight y + hamDist x y := by
  have hweight (z : I → Bool) : weight z = hammingDist z (fun _ => false) := by
    unfold weight hammingDist
    congr 1
    ext i
    cases z i <;> simp
  rw [hweight x, hweight y]
  change hammingDist x (fun _ => false) ≤ hammingDist y (fun _ => false) + hammingDist x y
  simpa only [add_comm] using
    (hammingDist_triangle x y (fun _ => false))

/-- Lemma 13 with threshold r+1: the output tail is bounded by the shifted input tail. -/
theorem hamming_tail_mass_le (d r : ℕ) (R : Matrix (I → Bool) (I → Bool) ℝ)
    (hcontract : ∀ v : (I → Bool) → ℝ, (∑ i, (R *ᵥ v) i ^ 2) ≤ ∑ i, v i ^ 2)
    (hband : ∀ i j, d < hamDist i j → R i j = 0) (v : (I → Bool) → ℝ) :
    upperMass weight r (R *ᵥ v) ≤ upperMass (fun j => weight j + d) r v := by
  apply upper_mass_mulVec_le weight d R hcontract _ r v
  intro i j hij
  have hdist := weight_le_weight_add_distance i j
  exact hband i j (by omega)

/-- Lemma 14 in its weighted-coordinate form for any unit input and Hamming-banded contraction. -/
theorem hamming_weighted_mass_sub_le (d : ℕ) (R : Matrix (I → Bool) (I → Bool) ℝ)
    (hcontract : ∀ v : (I → Bool) → ℝ, (∑ i, (R *ᵥ v) i ^ 2) ≤ ∑ i, v i ^ 2)
    (hband : ∀ i j, d < hamDist i j → R i j = 0) (v : (I → Bool) → ℝ)
    (hv : (∑ i, v i ^ 2) = 1) :
    (∑ i, (weight i : ℝ) * (R *ᵥ v) i ^ 2) - (∑ i, (weight i : ℝ) * v i ^ 2) ≤ d := by
  have hB (i : I → Bool) : weight i ≤ Fintype.card I := Finset.card_filter_le _ _
  have hshift (i j : I → Bool) (hij : weight j + d < weight i) : R i j = 0 := by
    have hdist := weight_le_weight_add_distance i j
    exact hband i j (by omega)
  have h := weighted_mass_mulVec_le weight (Fintype.card I) d hB R hcontract hshift v
  simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_one] at h
  exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h)

end Qatlib.Papers.ApproxDegree20.MainResults
