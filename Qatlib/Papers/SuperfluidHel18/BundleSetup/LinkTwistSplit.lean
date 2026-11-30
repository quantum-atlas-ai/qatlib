/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SuperfluidHel18.VanishCharge.ClebschAlgebra

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Twist and writhe content of the centerline helicity of a vortex bundle

[Kedia2018SuperfluidHelicity], Section VI, Eq. (9),
[DOI](https://doi.org/10.1103/PhysRevFluids.3.104702).
Equation (9) of that paper rewrites the centerline helicity of a bundle of `N`
equal-circulation vortex filaments, rescaled by the squared total circulation, as a
twist sum plus the average writhe. The rewrite takes the pairwise linking `L ij` of
distinct filaments as given data and uses the thin-tube decomposition
`L ij = Tw ij + Wr iʲ`, where `Tw ij` is the winding of filament `i` around filament `j`
and `Wr iʲ` is the writhe of `i` in the framing supplied by `j`.

This module isolates the exact finite-sum algebra of that rewrite for a finite family
of filaments with arbitrary real circulations.

* The general decomposition leaves an explicit frame-dispersion remainder
  `∑ i ≠ j, κ i κ j (Wr iʲ − Wr i)`.
* The remainder vanishes when the frame writhe of `i` equals its own writhe `Wr i`
  (the identification made implicitly by the paper), and also when it equals the
  writhe `Wr j` of the reference filament.
* For a common frame writhe `w`, the writhe content is `w` times the squared total
  circulation plus the squared-circulation weighted deviation of the filament
  writhes from `w`.

The result for non-uniform circulations rescales to a twist sum plus a
circulation-weighted average of the filament writhes, of which the equal-circulation
formula (9) is the special case. All statements are pure summation algebra: linking,
twist and writhe are real input data. Whether a thin-cored vortex bundle satisfies
the decomposition, and the time evolution of the twist term, are not proved here.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SuperfluidHel18.BundleSetup

open Filter
open Qatlib.Papers.SuperfluidHel18.VanishCharge
open scoped BigOperators Topology

/-! ### Off-diagonal sums -/

/-- The ordered off-diagonal sum `∑ i ≠ j, f i j` over a finite index type. -/
def offDiagonalPairSum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else f i j

/-- The circulation-weighted linking part is the off-diagonal sum of the weighted
linking data. -/
theorem linkingPart_eq_offDiagonalPairSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (link : ι → ι → ℝ) :
    linkingPart κ link = offDiagonalPairSum fun i j => κ i * κ j * link i j := rfl

/-- Off-diagonal sums are invariant under transposing the summed array. -/
theorem offDiagonalPairSum_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι → ℝ) :
    offDiagonalPairSum (fun i j => f j i) = offDiagonalPairSum f := by
  simp only [offDiagonalPairSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · have h' : j ≠ i := fun hc => h hc.symm
    simp [h, h']

/-- The diagonal entry of an array, written as a one-row sum with an off-diagonal
zero. -/
theorem diagonal_eq_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ) (i : ι) :
    f i i = ∑ j, if i = j then f i j else 0 := by
  simp

/-- Adding the diagonal to an off-diagonal sum gives the full double sum. -/
theorem offDiagonalPairSum_add_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι → ℝ) :
    offDiagonalPairSum f + ∑ i, f i i = ∑ i, ∑ j, f i j := by
  simp only [offDiagonalPairSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_eq_sum_ite f i, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Off-diagonal sums are additive in the summed array. -/
theorem offDiagonalPairSum_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ι → ℝ) :
    offDiagonalPairSum (fun i j => f i j + g i j)
      = offDiagonalPairSum f + offDiagonalPairSum g := by
  simp only [offDiagonalPairSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Off-diagonal sums are subtractive in the summed array. -/
theorem offDiagonalPairSum_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ι → ℝ) :
    offDiagonalPairSum (fun i j => f i j - g i j)
      = offDiagonalPairSum f - offDiagonalPairSum g := by
  simp only [offDiagonalPairSum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Off-diagonal sums are homogeneous in a scalar factor. -/
theorem offDiagonalPairSum_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : ι → ι → ℝ) :
    offDiagonalPairSum (fun i j => c * f i j) = c * offDiagonalPairSum f := by
  simp only [offDiagonalPairSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs <;> simp

/-- The weighted linking part is additive in the linking data. -/
theorem linkingPart_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (f g : ι → ι → ℝ) :
    linkingPart κ (fun i j => f i j + g i j) = linkingPart κ f + linkingPart κ g := by
  simp only [linkingPart]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · ring
  · rw [mul_add]

/-- The weighted linking part is subtractive in the linking data. -/
theorem linkingPart_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (f g : ι → ι → ℝ) :
    linkingPart κ (fun i j => f i j - g i j) = linkingPart κ f - linkingPart κ g := by
  simp only [linkingPart]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · ring
  · rw [mul_sub]

/-- The weighted linking part is invariant under transposing the linking data. -/
theorem linkingPart_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (f : ι → ι → ℝ) :
    linkingPart κ (fun i j => f j i) = linkingPart κ f := by
  simp only [linkingPart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · have h' : j ≠ i := fun hc => h hc.symm
    simp only [h, h']
    ring

/-- The off-diagonal antisymmetric part of a one-column array carries no weight: the
writhe of the reference filament and the writhe of the twisting filament enter the
weighted linking part with the same total weight. -/
theorem linkingPart_sub_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (w : ι → ℝ) :
    linkingPart κ (fun i j => w j - w i) = 0 := by
  have h : linkingPart κ (fun i j => w j - w i)
      = linkingPart κ (fun _ j => w j) - linkingPart κ (fun i _ => w i) :=
    linkingPart_sub κ (fun _ j => w j) (fun i _ => w i)
  have ht : linkingPart κ (fun i j => w j) = linkingPart κ (fun i _ => w i) :=
    linkingPart_transpose κ (fun i _ => w i)
  rw [h, ht, sub_self]

/-! ### The thin-tube decomposition -/

/-- Pairwise thin-tube decomposition of the linking data of a bundle: for distinct
filaments the linking of `i` with `j` is the twist of `i` around `j` plus the writhe
`frameWrithe i j` of `i` in the framing supplied by `j`. -/
def LinkTwistSplit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (link twist frameWrithe : ι → ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → link i j = twist i j + frameWrithe i j

/-- Rewriting a weighted linking part through a pointwise relation that holds off the
diagonal. -/
theorem linkingPart_congr_offDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) {link link' : ι → ι → ℝ}
    (h : ∀ i j, i ≠ j → link i j = link' i j) :
    linkingPart κ link = linkingPart κ link' := by
  simp only [linkingPart]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rfl
  · rw [h i j hij]

/-- Under the thin-tube decomposition the centerline helicity is the off-diagonal
twist sum, the off-diagonal frame-writhe sum and the self writhe part. -/
theorem centerlineHelicity_eq_of_linkTwistSplit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (link twist frameWrithe : ι → ι → ℝ) (wr : ι → ℝ)
    (hsplit : LinkTwistSplit link twist frameWrithe) :
    centerlineHelicity κ link wr =
      linkingPart κ twist + linkingPart κ frameWrithe + writhePart κ wr := by
  have hlink : linkingPart κ link
      = linkingPart κ (fun i j => twist i j + frameWrithe i j) :=
    linkingPart_congr_offDiagonal κ hsplit
  rw [centerlineHelicity, hlink, linkingPart_add]

/-- The off-diagonal sum of `κ i * κ j * w i` completed by its diagonal equals the total
circulation times the circulation-weighted sum of `w`. -/
theorem offDiagonalPairSum_weighted_add_writhePart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ w : ι → ℝ) :
    offDiagonalPairSum (fun i j => κ i * κ j * w i) + writhePart κ w
      = (∑ j, κ j) * ∑ i, κ i * w i := by
  have h1 := offDiagonalPairSum_add_diagonal (f := fun i j => κ i * κ j * w i)
  have h2 : ∑ i, κ i * κ i * w i = writhePart κ w := by
    simp only [writhePart, sq]
  have h3 : (∑ i, ∑ j, κ i * κ j * w i) = (∑ j, κ j) * ∑ i, κ i * w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h3] at h1
  exact h1

/-- The off-diagonal writhe content of the linking terms together with the self writhe
part is the total circulation times the circulation-weighted writhe sum. -/
theorem linkingPart_writhe_add_writhePart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ wr : ι → ℝ) :
    linkingPart κ (fun i _ => wr i) + writhePart κ wr
      = (∑ j, κ j) * ∑ i, κ i * wr i := by
  rw [linkingPart_eq_offDiagonalPairSum κ (fun i _ => wr i)]
  exact offDiagonalPairSum_weighted_add_writhePart κ wr

/-- Exact remainder form of the decomposition: writing the frame writhe as the
filament's own writhe plus a dispersion leaves the off-diagonal dispersion sum as the
only remainder. -/
theorem centerlineHelicity_eq_twist_total_writhe_dispersion {ι : Type*} [Fintype ι]
    [DecidableEq ι] (κ : ι → ℝ) (link twist frameWrithe : ι → ι → ℝ) (wr : ι → ℝ)
    (hsplit : LinkTwistSplit link twist frameWrithe) :
    centerlineHelicity κ link wr
      = linkingPart κ twist + (∑ j, κ j) * ∑ i, κ i * wr i
        + linkingPart κ (fun i j => frameWrithe i j - wr i) := by
  rw [centerlineHelicity_eq_of_linkTwistSplit κ link twist frameWrithe wr hsplit]
  have hW : linkingPart κ frameWrithe
      = linkingPart κ (fun i _ => wr i) + linkingPart κ (fun i j => frameWrithe i j - wr i) := by
    rw [← linkingPart_add κ (fun i _ => wr i) (fun i j => frameWrithe i j - wr i)]
    exact linkingPart_congr_offDiagonal κ fun i j _ => by ring
  rw [hW]
  linear_combination linkingPart_writhe_add_writhePart κ wr

/-- Closed form under the identification made by the paper: when the frame writhe of
every filament equals its own writhe, the centerline helicity is the twist sum plus
the total circulation times the circulation-weighted writhe sum. -/
theorem centerlineHelicity_eq_of_frameWrithe_eq_writhe {ι : Type*} [Fintype ι]
    [DecidableEq ι] (κ : ι → ℝ) (link twist frameWrithe : ι → ι → ℝ) (wr : ι → ℝ)
    (hsplit : LinkTwistSplit link twist frameWrithe)
    (hframe : ∀ i j, i ≠ j → frameWrithe i j = wr i) :
    centerlineHelicity κ link wr
      = linkingPart κ twist + (∑ j, κ j) * ∑ i, κ i * wr i := by
  rw [centerlineHelicity_eq_twist_total_writhe_dispersion κ link twist frameWrithe wr hsplit]
  have hzero : linkingPart κ (fun i j => frameWrithe i j - wr i) = 0 := by
    rw [linkingPart_congr_offDiagonal κ fun i j h => by
      show frameWrithe i j - wr i = (0 : ℝ)
      rw [hframe i j h]
      ring]
    simp [linkingPart]
  rw [hzero, add_zero]

/-- Closed form under reference attribution: when the frame writhe of `i` in the
framing of `j` equals the writhe of the reference filament `j`, the same reduced
formula holds. -/
theorem centerlineHelicity_eq_of_frameWrithe_eq_reference_writhe {ι : Type*} [Fintype ι]
    [DecidableEq ι] (κ : ι → ℝ) (link twist frameWrithe : ι → ι → ℝ) (wr : ι → ℝ)
    (hsplit : LinkTwistSplit link twist frameWrithe)
    (hframe : ∀ i j, i ≠ j → frameWrithe i j = wr j) :
    centerlineHelicity κ link wr
      = linkingPart κ twist + (∑ j, κ j) * ∑ i, κ i * wr i := by
  rw [centerlineHelicity_eq_twist_total_writhe_dispersion κ link twist frameWrithe wr hsplit]
  have hzero : linkingPart κ (fun i j => frameWrithe i j - wr i) = 0 := by
    rw [linkingPart_congr_offDiagonal κ fun i j h => by rw [hframe i j h]]
    exact linkingPart_sub_transpose κ wr
  rw [hzero, add_zero]

/-- Closed form under a common frame writhe: when the frame writhe is a single number
`w` for every ordered pair of distinct filaments (the writhe of a common core line),
the centerline helicity is the twist sum, plus `w` times the squared total
circulation, plus the squared-circulation weighted deviation of the filament writhes
from `w`. -/
theorem centerlineHelicity_eq_of_frameWrithe_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (link twist frameWrithe : ι → ι → ℝ) (wr : ι → ℝ) (w : ℝ)
    (hsplit : LinkTwistSplit link twist frameWrithe)
    (hframe : ∀ i j, i ≠ j → frameWrithe i j = w) :
    centerlineHelicity κ link wr
      = linkingPart κ twist + w * (∑ j, κ j) ^ 2 + ∑ i, κ i ^ 2 * (wr i - w) := by
  rw [centerlineHelicity_eq_of_linkTwistSplit κ link twist frameWrithe wr hsplit]
  have hW : linkingPart κ frameWrithe = linkingPart κ (fun i _ => w) :=
    linkingPart_congr_offDiagonal κ hframe
  have h2 : linkingPart κ (fun i _ => w) = w * ((∑ j, κ j) ^ 2 - ∑ i, κ i ^ 2) := by
    have hw := offDiagonalPairSum_weighted_add_writhePart κ (fun _ => w)
    have hwp : writhePart κ (fun _ => w) = w * ∑ i, κ i ^ 2 := by
      simp only [writhePart, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum : (∑ j, κ j) * ∑ i, κ i * w = w * (∑ j, κ j) ^ 2 := by
      rw [← Finset.sum_mul, sq]
      ring
    rw [hwp, hsum] at hw
    rw [linkingPart_eq_offDiagonalPairSum κ (fun i _ => w)]
    linear_combination hw
  rw [hW, h2]
  have h3 : ∑ i, κ i ^ 2 * (wr i - w)
      = (∑ i, κ i ^ 2 * wr i) - w * ∑ i, κ i ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [h3]
  show linkingPart κ twist + w * ((∑ j, κ j) ^ 2 - ∑ i, κ i ^ 2) + (∑ i, κ i ^ 2 * wr i)
      = linkingPart κ twist + w * (∑ j, κ j) ^ 2
        + ((∑ i, κ i ^ 2 * wr i) - w * ∑ i, κ i ^ 2)
  ring

/-- With symmetric linking data, the identification made by the paper forces the twist
of `i` around `j` and the twist of `j` around `i` to differ by the writhe difference;
in particular the pairwise twists are antisymmetric between filaments of equal writhe. -/
theorem twist_sub_transpose_eq_writhe_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (link twist : ι → ι → ℝ) (wr : ι → ℝ)
    (hsplit : LinkTwistSplit link twist (fun i _ => wr i))
    (hsymm : ∀ i j, link i j = link j i) (i j : ι) :
    twist i j - twist j i = wr j - wr i := by
  by_cases h : i = j
  · simp [h]
  · have h1 : link i j = twist i j + wr i := hsplit i j h
    have h2 : link j i = twist j i + wr j := hsplit j i (Ne.symm h)
    rw [hsymm i j] at h1
    linarith

/-! ### Rescaled forms -/

/-- The average writhe of a finite filament family, `N⁻¹ ∑ i, Wr i`. -/
def averageWrithe {ι : Type*} [Fintype ι] (wr : ι → ℝ) : ℝ :=
  (∑ i, wr i) / (Fintype.card ι : ℝ)

/-- Rescaling by the squared total circulation: the non-uniform form of the
decomposition. The writhe term is the circulation-weighted average of the filament
writhes. -/
theorem div_sq_totalCirculation_eq_of_frameWrithe_eq_writhe {ι : Type*} [Fintype ι]
    [DecidableEq ι] (κ : ι → ℝ) (link twist frameWrithe : ι → ι → ℝ) (wr : ι → ℝ)
    (hsplit : LinkTwistSplit link twist frameWrithe)
    (hframe : ∀ i j, i ≠ j → frameWrithe i j = wr i) (hK : ∑ j, κ j ≠ 0) :
    centerlineHelicity κ link wr / (∑ j, κ j) ^ 2
      = linkingPart κ twist / (∑ j, κ j) ^ 2 + ∑ i, (κ i / ∑ j, κ j) * wr i := by
  rw [centerlineHelicity_eq_of_frameWrithe_eq_writhe κ link twist frameWrithe wr hsplit hframe,
    add_div]
  have h1 : (∑ j, κ j) * (∑ i, κ i * wr i) / (∑ j, κ j) ^ 2
      = (∑ i, κ i * wr i) / ∑ j, κ j := by
    rw [sq]
    exact mul_div_mul_left _ _ hK
  rw [h1, Finset.sum_div]
  have h2 : (∑ i, κ i * wr i / ∑ j, κ j) = ∑ i, (κ i / ∑ j, κ j) * wr i :=
    Finset.sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div]
  rw [h2]

/-- The rescaled circulation weights sum to one, so the writhe term of the non-uniform
form is a weighted average of the filament writhes. -/
theorem sum_circulation_weights_eq_one {ι : Type*} [Fintype ι] (κ : ι → ℝ)
    (hK : ∑ j, κ j ≠ 0) :
    ∑ i, κ i / ∑ j, κ j = 1 := by
  rw [← Finset.sum_div]
  exact div_self hK

/-- Weighted-average lower bound: for nonnegative circulations with positive total, the
weighted writhe average is at least the smallest filament writhe. -/
theorem weighted_writhe_ge {ι : Type*} [Fintype ι] (κ : ι → ℝ) (wr : ι → ℝ)
    (hnn : ∀ i, 0 ≤ κ i) (hK : 0 < ∑ j, κ j) {a : ℝ} (ha : ∀ i, a ≤ wr i) :
    a ≤ ∑ i, (κ i / ∑ j, κ j) * wr i := by
  have h : a = ∑ i, (κ i / ∑ j, κ j) * a := by
    rw [← Finset.sum_mul, sum_circulation_weights_eq_one κ hK.ne', one_mul]
  rw [h]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (ha i) (div_nonneg (hnn i) hK.le)

/-- Weighted-average upper bound: for nonnegative circulations with positive total, the
weighted writhe average is at most the largest filament writhe. -/
theorem weighted_writhe_le {ι : Type*} [Fintype ι] (κ : ι → ℝ) (wr : ι → ℝ)
    (hnn : ∀ i, 0 ≤ κ i) (hK : 0 < ∑ j, κ j) {b : ℝ} (hb : ∀ i, wr i ≤ b) :
    ∑ i, (κ i / ∑ j, κ j) * wr i ≤ b := by
  have h : (∑ i, (κ i / ∑ j, κ j) * b) = b := by
    rw [← Finset.sum_mul, sum_circulation_weights_eq_one κ hK.ne', one_mul]
  rw [← h]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hb i) (div_nonneg (hnn i) hK.le)

/-- For equal circulations the weighted linking part factors out the squared common
circulation. -/
theorem linkingPart_const_apply {n : ℕ} (κ₀ : ℝ) (f : Fin n → Fin n → ℝ) :
    linkingPart (fun _ => κ₀) f = κ₀ ^ 2 * offDiagonalPairSum f := by
  simp only [linkingPart, offDiagonalPairSum, Finset.mul_sum, pow_two]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The self writhe part of equal circulations is the squared common circulation times
the writhe sum. -/
theorem writhePart_const_apply {n : ℕ} (κ₀ : ℝ) (wr : Fin n → ℝ) :
    writhePart (fun _ => κ₀) wr = κ₀ ^ 2 * ∑ i, wr i := by
  simp only [writhePart, Finset.mul_sum]

/-- The squared circulation weights of equal circulations factor out of any
squared-circulation weighted sum. -/
theorem sq_weighted_const_apply {n : ℕ} (κ₀ : ℝ) (v : Fin n → ℝ) :
    ∑ i, (fun _ : Fin n => κ₀) i ^ 2 * v i = κ₀ ^ 2 * ∑ i, v i := by
  simp only [Finset.mul_sum, pow_two]

/-- The total circulation of `n` equal filaments. -/
theorem sum_const_apply {n : ℕ} (κ₀ : ℝ) : ∑ _j : Fin n, κ₀ = (n : ℝ) * κ₀ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Equation (9) of the paper before rescaling, first equality: for `n` filaments of
common circulation `κ₀`, the centerline helicity is `κ₀²` times the off-diagonal sum of
`Tw ij + Wr i` plus `κ₀²` times the writhe sum. -/
theorem centerlineHelicity_const_eq_split_sum {n : ℕ} (κ₀ : ℝ)
    (link twist : Fin n → Fin n → ℝ) (wr : Fin n → ℝ)
    (hsplit : LinkTwistSplit link twist (fun i _ => wr i)) :
    centerlineHelicity (fun _ => κ₀) link wr
      = κ₀ ^ 2 * (offDiagonalPairSum (fun i j => twist i j + wr i) + ∑ i, wr i) := by
  have h1 := centerlineHelicity_eq_of_linkTwistSplit (fun _ : Fin n => κ₀) link twist
    (fun i _ => wr i) wr hsplit
  rw [h1, ← linkingPart_add (fun _ : Fin n => κ₀) twist (fun i _ => wr i),
    linkingPart_const_apply κ₀ (fun i j => twist i j + wr i), writhePart_const_apply]
  ring

/-- Equation (9) of the paper before rescaling, second equality: the writhe content of
the linking terms joins the self term, leaving `n` times the writhe sum. -/
theorem centerlineHelicity_const_eq_twist_add_writhe {n : ℕ} (κ₀ : ℝ)
    (link twist : Fin n → Fin n → ℝ) (wr : Fin n → ℝ)
    (hsplit : LinkTwistSplit link twist (fun i _ => wr i)) :
    centerlineHelicity (fun _ => κ₀) link wr
      = κ₀ ^ 2 * (offDiagonalPairSum twist + (n : ℝ) * ∑ i, wr i) := by
  have h := centerlineHelicity_eq_of_frameWrithe_eq_writhe (fun _ : Fin n => κ₀) link twist
    (fun i _ => wr i) wr hsplit (fun i j _ => rfl)
  rw [h, linkingPart_const_apply κ₀ twist, sum_const_apply, ← Finset.mul_sum]
  ring

/-- Equation (9) of the paper, equal-circulation form: the centerline helicity rescaled
by the squared total circulation `Nκ₀` is the off-diagonal twist sum divided by `N²`
plus the average writhe. -/
theorem div_sq_totalCirculation_const_eq_twist_add_averageWrithe {n : ℕ} (hn : n ≠ 0)
    (κ₀ : ℝ) (hκ : κ₀ ≠ 0) (link twist : Fin n → Fin n → ℝ) (wr : Fin n → ℝ)
    (hsplit : LinkTwistSplit link twist (fun i _ => wr i)) :
    centerlineHelicity (fun _ => κ₀) link wr / ((n : ℝ) * κ₀) ^ 2
      = (1 / (n : ℝ) ^ 2) * offDiagonalPairSum twist + averageWrithe wr := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [centerlineHelicity_const_eq_twist_add_writhe κ₀ link twist wr hsplit,
    averageWrithe, Fintype.card_fin, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hn' hκ))]
  field_simp

/-- The two equalities printed as equation (9) of the paper, for `n` filaments of
common circulation `κ₀`. -/
theorem div_sq_totalCirculation_const_eq_printed {n : ℕ} (hn : n ≠ 0) (κ₀ : ℝ)
    (hκ : κ₀ ≠ 0) (link twist : Fin n → Fin n → ℝ) (wr : Fin n → ℝ)
    (hsplit : LinkTwistSplit link twist (fun i _ => wr i)) :
    centerlineHelicity (fun _ => κ₀) link wr / ((n : ℝ) * κ₀) ^ 2
        = (1 / (n : ℝ) ^ 2) * offDiagonalPairSum (fun i j => twist i j + wr i)
          + (1 / (n : ℝ) ^ 2) * ∑ i, wr i
      ∧ centerlineHelicity (fun _ => κ₀) link wr / ((n : ℝ) * κ₀) ^ 2
        = (1 / (n : ℝ) ^ 2) * offDiagonalPairSum twist + (1 / (n : ℝ)) * ∑ i, wr i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hden := pow_ne_zero 2 (mul_ne_zero hn' hκ)
  constructor
  · rw [centerlineHelicity_const_eq_split_sum κ₀ link twist wr hsplit, div_eq_iff hden]
    field_simp
  · rw [centerlineHelicity_const_eq_twist_add_writhe κ₀ link twist wr hsplit,
    div_eq_iff hden]
    field_simp

/-- Rescaled equal-circulation form under a common frame writhe `w`: the writhe content
of equation (9) splits into the common frame writhe and the squared-circulation
weighted deviation of the filament writhes from it, divided by `N²`. -/
theorem div_sq_totalCirculation_const_eq_twist_add_frame_add_deviation {n : ℕ}
    (hn : n ≠ 0) (κ₀ : ℝ) (hκ : κ₀ ≠ 0) (link twist : Fin n → Fin n → ℝ)
    (wr : Fin n → ℝ) (w : ℝ)
    (hsplit : LinkTwistSplit link twist (fun _ _ => w)) :
    centerlineHelicity (fun _ => κ₀) link wr / ((n : ℝ) * κ₀) ^ 2
      = (1 / (n : ℝ) ^ 2) * offDiagonalPairSum twist + w
        + (1 / (n : ℝ) ^ 2) * ∑ i, (wr i - w) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [centerlineHelicity_eq_of_frameWrithe_const _ link twist (fun _ _ => w) wr w hsplit
    (fun i j _ => rfl), linkingPart_const_apply, sq_weighted_const_apply, sum_const_apply,
    div_eq_iff (pow_ne_zero 2 (mul_ne_zero hn' hκ))]
  field_simp

/-- The average writhe is bounded by a common bound on the filament writhes. -/
theorem abs_averageWrithe_le {ι : Type*} [Fintype ι] [Nonempty ι] (wr : ι → ℝ) {W : ℝ}
    (hwr : ∀ i, |wr i| ≤ W) :
    |averageWrithe wr| ≤ W := by
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι)
  rw [averageWrithe, abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
  calc |∑ i, wr i| ≤ ∑ i, |wr i| := Finset.abs_sum_le_sum_abs wr Finset.univ
    _ ≤ ∑ i, W := Finset.sum_le_sum fun i _ => hwr i
    _ = (Fintype.card ι : ℝ) * W := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = W * (Fintype.card ι : ℝ) := mul_comm _ _

/-- The dynamical reading of equation (9): along a family of bundles whose linking data
admit the decomposition at every stage and whose average writhe converges to `W₀`, the
rescaled centerline helicity converges to `W₀` exactly when the rescaled twist sum
tends to zero. The convergence of the writhe is a hypothesis; no vortex dynamics is
used or proved. -/
theorem tendsto_div_sq_totalCirculation_iff_tendsto_twist {n : ℕ} (hn : n ≠ 0) (κ₀ : ℝ)
    (hκ : κ₀ ≠ 0) {F : Filter ℝ} (link twist : ℝ → Fin n → Fin n → ℝ)
    (wr : ℝ → Fin n → ℝ)
    (hsplit : ∀ t, LinkTwistSplit (link t) (twist t) (fun i _ => wr t i)) (W₀ : ℝ)
    (hwr : Tendsto (fun t => averageWrithe (wr t)) F (𝓝 W₀)) :
    Tendsto (fun t => centerlineHelicity (fun _ => κ₀) (link t) (wr t)
        / ((n : ℝ) * κ₀) ^ 2) F (𝓝 W₀)
      ↔ Tendsto (fun t => (1 / (n : ℝ) ^ 2) * offDiagonalPairSum (twist t)) F (𝓝 0) := by
  have hfun : (fun t => centerlineHelicity (fun _ => κ₀) (link t) (wr t)
      / ((n : ℝ) * κ₀) ^ 2)
      = fun t => (1 / (n : ℝ) ^ 2) * offDiagonalPairSum (twist t) + averageWrithe (wr t) := by
    funext t
    exact div_sq_totalCirculation_const_eq_twist_add_averageWrithe hn κ₀ hκ (link t)
      (twist t) (wr t) (hsplit t)
  rw [hfun]
  constructor
  · intro h
    have hsub : Tendsto (fun t => ((1 / (n : ℝ) ^ 2) * offDiagonalPairSum (twist t)
        + averageWrithe (wr t)) - averageWrithe (wr t)) F (𝓝 (W₀ - W₀)) := h.sub hwr
    simpa using hsub
  · intro h
    have hadd : Tendsto (fun t => (1 / (n : ℝ) ^ 2) * offDiagonalPairSum (twist t)
        + averageWrithe (wr t)) F (𝓝 (0 + W₀)) := h.add hwr
    simpa using hadd

end Qatlib.Papers.SuperfluidHel18.BundleSetup
