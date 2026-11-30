/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SuperfluidHel18.BundleSetup.LinkedPairBundles

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Twist–writhe decomposition consumers

Concrete bundles check the twist–writhe decomposition of the centerline helicity of a
vortex bundle against directly evaluated sums: the reduced formula on linking data that
satisfy the identification made by the paper, the exact remainder on data that violate
it, the common-frame-writhe and non-uniform weighted forms, the Hopf pair of planar
circles, and the rotating ribbon over the unit circle.
-/

set_option autoImplicit false
set_option warningAsError true

open Filter
open Set
open Qatlib.Papers.SuperfluidHel18.CenterlineCL
open Qatlib.Papers.SuperfluidHel18.SeifertCWF
open Qatlib.Papers.SuperfluidHel18.VanishCharge
open Qatlib.Papers.SuperfluidHel18.BundleSetup
open scoped Topology

/-! ### Three filaments satisfying the identification -/

/-- The linking data of three filaments with writhes `1/2, -1, 2` decompose with the
frame writhe equal to each filament's own writhe. -/
example : LinkTwistSplit
    (fun i j : Fin 3 => if i = j then 100 else (i : ℝ) ^ 2 - (j : ℝ) + ![1 / 2, -1, 2] i)
    (fun i j : Fin 3 => (i : ℝ) ^ 2 - (j : ℝ)) (fun i _ : Fin 3 => ![1 / 2, -1, 2] i) := by
  intro i j hij
  dsimp only
  split_ifs with h
  · exact absurd h hij
  · rfl

/-- The centerline helicity of the three filaments with circulations `1, 2, 3` is `45`
when evaluated directly from the linking and writhe data. -/
example : centerlineHelicity (![1, 2, 3] : Fin 3 → ℝ)
    (fun i j : Fin 3 => if i = j then 100 else (i : ℝ) ^ 2 - (j : ℝ) + ![1 / 2, -1, 2] i)
    (![1 / 2, -1, 2] : Fin 3 → ℝ) = 45 := by
  norm_num [centerlineHelicity, linkingPart, writhePart, Fin.sum_univ_three]

/-- The twist sum is `18` and the circulation-weighted writhe sum is `27`. -/
example : linkingPart (![1, 2, 3] : Fin 3 → ℝ) (fun i j : Fin 3 => (i : ℝ) ^ 2 - (j : ℝ))
    = 18 := by
  norm_num [linkingPart, Fin.sum_univ_three]

example : (∑ j : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) j) * ∑ i, (![1, 2, 3] : Fin 3 → ℝ) i
    * (![1 / 2, -1, 2] : Fin 3 → ℝ) i = 27 := by
  norm_num [Fin.sum_univ_three]

/-- The reduced formula: the centerline helicity is the twist sum plus the total
circulation times the circulation-weighted writhe sum. -/
example : centerlineHelicity (![1, 2, 3] : Fin 3 → ℝ)
      (fun i j : Fin 3 => if i = j then 100 else (i : ℝ) ^ 2 - (j : ℝ) + ![1 / 2, -1, 2] i)
      (![1 / 2, -1, 2] : Fin 3 → ℝ)
    = linkingPart (![1, 2, 3] : Fin 3 → ℝ) (fun i j : Fin 3 => (i : ℝ) ^ 2 - (j : ℝ))
      + (∑ j, (![1, 2, 3] : Fin 3 → ℝ) j) * ∑ i, (![1, 2, 3] : Fin 3 → ℝ) i
        * (![1 / 2, -1, 2] : Fin 3 → ℝ) i :=
  centerlineHelicity_eq_of_frameWrithe_eq_writhe _ _ _ _ _ (by
    intro i j hij
    dsimp only
    split_ifs with h
    · exact absurd h hij
    · rfl) (fun _ _ _ => rfl)

/-- With reference attribution the same data give the same reduced formula: the twist of
`i` around `j` absorbs the writhe difference and the frame writhe is the writhe of `j`. -/
example : centerlineHelicity (![1, 2, 3] : Fin 3 → ℝ)
      (fun i j : Fin 3 => if i = j then 100 else (i : ℝ) ^ 2 - (j : ℝ) + ![1 / 2, -1, 2] i)
      (![1 / 2, -1, 2] : Fin 3 → ℝ)
    = linkingPart (![1, 2, 3] : Fin 3 → ℝ)
        (fun i j : Fin 3 => (i : ℝ) ^ 2 - (j : ℝ) + (![1 / 2, -1, 2] : Fin 3 → ℝ) i
          - (![1 / 2, -1, 2] : Fin 3 → ℝ) j)
      + (∑ j, (![1, 2, 3] : Fin 3 → ℝ) j) * ∑ i, (![1, 2, 3] : Fin 3 → ℝ) i
        * (![1 / 2, -1, 2] : Fin 3 → ℝ) i :=
  centerlineHelicity_eq_of_frameWrithe_eq_reference_writhe _ _ _ _ _ (by
    intro i j hij
    dsimp only
    split_ifs with h
    · exact absurd h hij
    · ring) (fun _ _ _ => rfl)

/-- Equal circulations on the same geometry: the printed chain of equalities of equation
(9) starts from the off-diagonal sum of `Tw + Wr` plus the writhe sum. -/
example : centerlineHelicity (fun _ : Fin 3 => 2)
      (fun i j : Fin 3 => if i = j then 100 else (i : ℝ) ^ 2 - (j : ℝ) + ![1 / 2, -1, 2] i)
      (![1 / 2, -1, 2] : Fin 3 → ℝ) / ((3 : ℝ) * 2) ^ 2
    = (1 / (3 : ℝ) ^ 2) * offDiagonalPairSum
        (fun i j : Fin 3 => (i : ℝ) ^ 2 - (j : ℝ) + (![1 / 2, -1, 2] : Fin 3 → ℝ) i)
      + (1 / (3 : ℝ) ^ 2) * ∑ i, (![1 / 2, -1, 2] : Fin 3 → ℝ) i
  ∧ centerlineHelicity (fun _ : Fin 3 => 2)
      (fun i j : Fin 3 => if i = j then 100 else (i : ℝ) ^ 2 - (j : ℝ) + ![1 / 2, -1, 2] i)
      (![1 / 2, -1, 2] : Fin 3 → ℝ) / ((3 : ℝ) * 2) ^ 2
    = (1 / (3 : ℝ) ^ 2) * offDiagonalPairSum (fun i j : Fin 3 => (i : ℝ) ^ 2 - (j : ℝ))
      + (1 / (3 : ℝ)) * ∑ i, (![1 / 2, -1, 2] : Fin 3 → ℝ) i :=
  div_sq_totalCirculation_const_eq_printed (n := 3) (by norm_num) 2 (by norm_num) _ _ _
    (by
      intro i j hij
      dsimp only
      split_ifs with h
      · exact absurd h hij
      · rfl)

/-- Numerically, both sides of the second equality are `17/18`: the twist term `4/9` plus
the average writhe `1/2`. -/
example : centerlineHelicity (fun _ : Fin 3 => 2)
      (fun i j : Fin 3 => if i = j then 100 else (i : ℝ) ^ 2 - (j : ℝ) + ![1 / 2, -1, 2] i)
      (![1 / 2, -1, 2] : Fin 3 → ℝ) / ((3 : ℝ) * 2) ^ 2 = 17 / 18 := by
  norm_num [centerlineHelicity, linkingPart, writhePart, Fin.sum_univ_three]

example : offDiagonalPairSum (fun i j : Fin 3 => (i : ℝ) ^ 2 - (j : ℝ)) = 4 := by
  norm_num [offDiagonalPairSum, Fin.sum_univ_three]

example : averageWrithe (![1 / 2, -1, 2] : Fin 3 → ℝ) = 1 / 2 := by
  norm_num [averageWrithe, Fin.sum_univ_three]

/-- The average writhe of the three filaments is bounded by the largest absolute writhe. -/
example : |averageWrithe (![1 / 2, -1, 2] : Fin 3 → ℝ)| ≤ 2 :=
  abs_averageWrithe_le (![1 / 2, -1, 2] : Fin 3 → ℝ) (by
    intro i
    fin_cases i <;> norm_num)

/-! ### Data violating the identification -/

/-- Two unit-circulation filaments with zero writhes, zero twist and linking one in both
directions: the decomposition holds with frame writhe one. -/
example : LinkTwistSplit (fun i j : Fin 2 => if i = j then (0 : ℝ) else 1)
    (fun _ _ : Fin 2 => (0 : ℝ)) (fun i j : Fin 2 => if i = j then (0 : ℝ) else 1) := by
  intro i j hij
  dsimp only
  split_ifs with h
  · exact absurd h hij
  · ring

/-- The identification made by the paper fails for these data: the frame writhe is one
while the filaments' own writhes vanish. -/
example (h : ∀ i j : Fin 2, i ≠ j →
    (fun i j : Fin 2 => if i = j then (0 : ℝ) else 1) i j = (fun _ : Fin 2 => (0 : ℝ)) i) :
    False := by
  have := h 0 1 (by decide)
  norm_num at this

/-- The centerline helicity of these data is `2`. -/
example : centerlineHelicity (fun _ : Fin 2 => (1 : ℝ))
    (fun i j => if i = j then (0 : ℝ) else 1) (fun _ => 0) = 2 := by
  norm_num [centerlineHelicity, linkingPart, writhePart, Fin.sum_univ_two]

/-- The reduced formula of the paper evaluates to `0` on these data. -/
example : linkingPart (fun _ : Fin 2 => (1 : ℝ)) (fun _ _ => (0 : ℝ))
    + (∑ _j : Fin 2, (1 : ℝ)) * ∑ _i : Fin 2, (1 : ℝ) * 0 = 0 := by
  norm_num [linkingPart, Fin.sum_univ_two]

/-- The exact remainder formula accounts for the difference: the frame dispersion sum is
`2`, the full centerline helicity. -/
example : centerlineHelicity (fun _ : Fin 2 => (1 : ℝ))
      (fun i j => if i = j then (0 : ℝ) else 1) (fun _ => 0)
    = linkingPart (fun _ : Fin 2 => 1) (fun _ _ => (0 : ℝ))
      + (∑ _j : Fin 2, (1 : ℝ)) * ∑ _i : Fin 2, (1 : ℝ) * 0
      + linkingPart (fun _ : Fin 2 => 1) (fun i j : Fin 2 => (if i = j then (0 : ℝ) else 1) - 0) :=
  centerlineHelicity_eq_twist_total_writhe_dispersion _ _ _ _ _ (by
    intro i j hij
    dsimp only
    split_ifs with h
    · exact absurd h hij
    · ring)

example : linkingPart (fun _ : Fin 2 => 1)
    (fun i j : Fin 2 => (if i = j then (0 : ℝ) else 1) - 0) = 2 := by
  norm_num [linkingPart, Fin.sum_univ_two]

/-! ### A common frame writhe -/

/-- Two filaments with circulations `1, 2`, writhes `1, 3`, twists `1` and `2` in the two
directions and a common frame writhe `1`. -/
example : LinkTwistSplit (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 2)
    (fun i j : Fin 2 => if i = j then 0 else (i : ℝ) + 1) (fun _ _ : Fin 2 => 1) := by
  intro i j hij
  dsimp only
  split_ifs with h
  · exact absurd h hij
  · ring

/-- The centerline helicity of these data is `23`. -/
example : centerlineHelicity (![1, 2] : Fin 2 → ℝ) (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 2)
    (![1, 3] : Fin 2 → ℝ) = 23 := by
  norm_num [centerlineHelicity, linkingPart, writhePart, Fin.sum_univ_two]

/-- Closed form with a common frame writhe: twist sum `6`, frame writhe `1` times the
squared total circulation `9`, and squared-circulation weighted deviation `8`. -/
example : centerlineHelicity (![1, 2] : Fin 2 → ℝ) (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 2)
      (![1, 3] : Fin 2 → ℝ)
    = linkingPart (![1, 2] : Fin 2 → ℝ) (fun i j : Fin 2 => if i = j then 0 else (i : ℝ) + 1)
      + 1 * (∑ j, (![1, 2] : Fin 2 → ℝ) j) ^ 2
      + ∑ i, (![1, 2] : Fin 2 → ℝ) i ^ 2 * ((![1, 3] : Fin 2 → ℝ) i - 1) :=
  centerlineHelicity_eq_of_frameWrithe_const _ _ _ _ _ _ (by
    intro i j hij
    dsimp only
    split_ifs with h
    · exact absurd h hij
    · ring) (fun _ _ _ => rfl)

example : linkingPart (![1, 2] : Fin 2 → ℝ) (fun i j : Fin 2 => if i = j then 0 else (i : ℝ) + 1)
      + 1 * (∑ j, (![1, 2] : Fin 2 → ℝ) j) ^ 2
      + ∑ i, (![1, 2] : Fin 2 → ℝ) i ^ 2 * ((![1, 3] : Fin 2 → ℝ) i - 1) = 23 := by
  norm_num [linkingPart, Fin.sum_univ_two]

/-- Rescaled with equal circulations the common-frame-writhe form reads twist, frame
writhe, and deviation divided by `N²`. -/
example : centerlineHelicity (fun _ : Fin 2 => (1 : ℝ))
      (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 2) (![1, 3] : Fin 2 → ℝ)
        / ((2 : ℝ) * 1) ^ 2
    = (1 / (2 : ℝ) ^ 2) * offDiagonalPairSum (fun i j : Fin 2 => if i = j then 0 else (i : ℝ) + 1)
      + 1 + (1 / (2 : ℝ) ^ 2) * ∑ i, ((![1, 3] : Fin 2 → ℝ) i - 1) :=
  div_sq_totalCirculation_const_eq_twist_add_frame_add_deviation (n := 2) (by norm_num) 1
    (by norm_num) _ _ _ _ (by
      intro i j hij
      dsimp only
      split_ifs with h
      · exact absurd h hij
      · ring)

/-- Numerically the rescaled helicity is `9/4`: twist `3/4`, frame writhe `1`, deviation `1/2`. -/
example : centerlineHelicity (fun _ : Fin 2 => (1 : ℝ))
      (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 2) (![1, 3] : Fin 2 → ℝ)
        / ((2 : ℝ) * 1) ^ 2 = 9 / 4 := by
  norm_num [centerlineHelicity, linkingPart, writhePart, Fin.sum_univ_two]

/-- With symmetric linking data the twists in the two directions differ by the writhe
difference: `(5 - 1) - (5 - 3) = 3 - 1`. -/
example : (if (0 : Fin 2) = 1 then (0 : ℝ) else 5 - (![1, 3] : Fin 2 → ℝ) 0)
    - (if (1 : Fin 2) = 0 then (0 : ℝ) else 5 - (![1, 3] : Fin 2 → ℝ) 1) = 3 - 1 :=
  twist_sub_transpose_eq_writhe_sub (fun i j : Fin 2 => if i = j then 7 else 5)
    (fun i j : Fin 2 => if i = j then 0 else 5 - (![1, 3] : Fin 2 → ℝ) i) (![1, 3] : Fin 2 → ℝ)
    (by
      intro i j hij
      dsimp only
      split_ifs with h
      · exact absurd h hij
      · ring) (by
      intro i j
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]) 0 1

/-! ### Non-uniform weighted form -/

example : LinkTwistSplit (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 1 + (![1, 3] : Fin 2 → ℝ) i)
    (fun i j : Fin 2 => if i = j then 0 else (i : ℝ) + 1) (fun i _ : Fin 2 => (![1, 3] : Fin 2 → ℝ) i) := by
  intro i j hij
  dsimp only
  split_ifs with h
  · exact absurd h hij
  · rfl

/-- The centerline helicity of the two filaments with circulations `1, 2` and writhes
`1, 3` is `27`. -/
example : centerlineHelicity (![1, 2] : Fin 2 → ℝ)
    (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 1 + (![1, 3] : Fin 2 → ℝ) i)
    (![1, 3] : Fin 2 → ℝ) = 27 := by
  norm_num [centerlineHelicity, linkingPart, writhePart, Fin.sum_univ_two]

/-- Rescaled by the squared total circulation `9` the helicity is the rescaled twist sum
`6/9` plus the circulation-weighted writhe average `1/3 · 1 + 2/3 · 3`. -/
example : centerlineHelicity (![1, 2] : Fin 2 → ℝ)
      (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 1 + (![1, 3] : Fin 2 → ℝ) i)
      (![1, 3] : Fin 2 → ℝ)
        / (∑ j, (![1, 2] : Fin 2 → ℝ) j) ^ 2
    = linkingPart (![1, 2] : Fin 2 → ℝ) (fun i j : Fin 2 => if i = j then 0 else (i : ℝ) + 1)
        / (∑ j, (![1, 2] : Fin 2 → ℝ) j) ^ 2
      + ∑ i, ((![1, 2] : Fin 2 → ℝ) i / ∑ j, (![1, 2] : Fin 2 → ℝ) j) * (![1, 3] : Fin 2 → ℝ) i :=
  div_sq_totalCirculation_eq_of_frameWrithe_eq_writhe _ _ _ _ _ (by
    intro i j hij
    dsimp only
    split_ifs with h
    · exact absurd h hij
    · rfl) (fun _ _ _ => rfl) (by norm_num [Fin.sum_univ_two])

example : centerlineHelicity (![1, 2] : Fin 2 → ℝ)
      (fun i j : Fin 2 => if i = j then 7 else (i : ℝ) + 1 + (![1, 3] : Fin 2 → ℝ) i)
      (![1, 3] : Fin 2 → ℝ)
      / (∑ j, (![1, 2] : Fin 2 → ℝ) j) ^ 2 = 3 := by
  norm_num [centerlineHelicity, linkingPart, writhePart, Fin.sum_univ_two]

/-- The rescaled circulation weights sum to one. -/
example : ∑ i, ((![1, 2] : Fin 2 → ℝ) i / ∑ j, (![1, 2] : Fin 2 → ℝ) j) = 1 :=
  sum_circulation_weights_eq_one _ (by norm_num [Fin.sum_univ_two])

/-- The circulation-weighted writhe average `7/3` lies between the smallest and largest
filament writhes. -/
example : (1 : ℝ) ≤ ∑ i, ((![1, 2] : Fin 2 → ℝ) i / ∑ j, (![1, 2] : Fin 2 → ℝ) j)
    * (![1, 3] : Fin 2 → ℝ) i :=
  weighted_writhe_ge _ _ (by intro i; fin_cases i <;> simp) (by norm_num [Fin.sum_univ_two])
    (a := 1) (by intro i; fin_cases i <;> simp)

example : ∑ i, ((![1, 2] : Fin 2 → ℝ) i / ∑ j, (![1, 2] : Fin 2 → ℝ) j)
      * (![1, 3] : Fin 2 → ℝ) i ≤ 3 :=
  weighted_writhe_le _ _ (by intro i; fin_cases i <;> simp) (by norm_num [Fin.sum_univ_two])
    (b := 3) (by intro i; fin_cases i <;> simp)

/-- The circulation-weighted writhe average is `7/3`. -/
example : ∑ i, ((![1, 2] : Fin 2 → ℝ) i / ∑ j, (![1, 2] : Fin 2 → ℝ) j)
    * (![1, 3] : Fin 2 → ℝ) i = 7 / 3 := by
  norm_num [Fin.sum_univ_two]

/-! ### The Hopf pair of planar circles -/

/-- Both ordered pairs of the Hopf bundle have Gauss linking one. -/
example (u : ℝ) (hu : 0 < u) :
    gaussLinking (hopfPairFilaments u 0) (hopfPairFilaments u 1) = 1 :=
  gaussLinking_hopfPairFilaments_zero_one u hu

example (u : ℝ) (hu : 0 < u) :
    gaussLinking (hopfPairFilaments u 1) (hopfPairFilaments u 0) = 1 :=
  gaussLinking_hopfPairFilaments_one_zero u hu

/-- Both filaments are planar, so their Gauss self integrals vanish. -/
example (u : ℝ) (hu : 0 < u) : gaussWrithe (hopfPairFilaments u 1) = 0 :=
  gaussWrithe_hopfPairFilaments_eq_zero u hu 1

example (u : ℝ) (hu : 0 < u) (i : Fin 2) :
    gaussLinking (hopfPairFilaments u i) (hopfPairFilaments u i) = 0 := by
  rw [gaussLinking_hopfPairFilaments u hu i i]
  simp

/-- The centerline helicity of the Hopf bundle with circulations `1, 2` is `4`, all of it
linking. -/
example (u : ℝ) (hu : 0 < u) :
    centerlineHelicityGaussSelf (![1, 2] : Fin 2 → ℝ) (hopfPairFilaments u) = 4 := by
  rw [centerlineHelicityGaussSelf_hopfPair u hu]
  norm_num

/-- With equal circulations the rescaled helicity of equation (9) is `1/2`. -/
example (u : ℝ) (hu : 0 < u) :
    centerlineHelicityGaussSelf (fun _ : Fin 2 => 3) (hopfPairFilaments u)
        / ((2 : ℝ) * 3) ^ 2 = 1 / 2 :=
  div_sq_totalCirculation_hopfPair u hu 3 (by norm_num)

/-- The same value through the general theorem: the rescaled helicity is the rescaled
twist sum plus the average writhe. -/
example (u : ℝ) :
    centerlineHelicityGaussSelf (fun _ : Fin 2 => 3) (hopfPairFilaments u)
        / ((2 : ℝ) * 3) ^ 2
      = (1 / (2 : ℝ) ^ 2) * offDiagonalPairSum (fun i j => gaussLinking (hopfPairFilaments u i)
          (hopfPairFilaments u j) - gaussWrithe (hopfPairFilaments u i))
        + averageWrithe (fun i => gaussWrithe (hopfPairFilaments u i)) :=
  div_sq_totalCirculation_const_eq_twist_add_averageWrithe (n := 2) (by norm_num) 3
    (by norm_num) _ _ _ (linkTwistSplit_hopfPair u)

/-- The twist sum is `2` and the average writhe vanishes: the rescaled helicity is `1/2`. -/
example (u : ℝ) (hu : 0 < u) :
    (1 / (2 : ℝ) ^ 2) * offDiagonalPairSum (fun i j => gaussLinking (hopfPairFilaments u i)
        (hopfPairFilaments u j) - gaussWrithe (hopfPairFilaments u i))
      + averageWrithe (fun i => gaussWrithe (hopfPairFilaments u i)) = 1 / 2 := by
  rw [offDiagonalPairSum_hopfPair_twist u hu, averageWrithe_hopfPair u hu]
  norm_num

/-- The non-uniform weighted form on the Hopf bundle with circulations `1, 2`: the rescaled
helicity `4/9` is the rescaled twist sum. -/
example (u : ℝ) (hu : 0 < u) :
    centerlineHelicityGaussSelf (![1, 2] : Fin 2 → ℝ) (hopfPairFilaments u)
        / (∑ j, (![1, 2] : Fin 2 → ℝ) j) ^ 2 = 4 / 9 := by
  rw [centerlineHelicityGaussSelf_hopfPair u hu]
  norm_num [Fin.sum_univ_two]

/-! ### The rotating ribbon over the unit circle -/

/-- A narrow offset of the unit circle along the once-rotating normal has Gauss linking
`-1` with the circle. -/
example : ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
    (∀ s t, circleCurve s ≠ normalRibbonPoint circleCurve (circleRibbonNormal (1 : ℤ)) a t)
    ∧ gaussLinking circleCurve
        (normalRibbonPoint circleCurve (circleRibbonNormal (1 : ℤ)) a) = -1 :=
  by simpa using circleRibbon_gaussLinking_offset 1

/-- The centerline helicity of the circle ribbon bundle with circulations `1, 1` is the
twist term `-2` plus the offset's own Gauss writhe. -/
example : ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
    centerlineHelicityGaussSelf (fun _ : Fin 2 => 1)
        (ribbonPairFilaments circleCurve (circleRibbonNormal (1 : ℤ)) a)
      = -2 + gaussWrithe (normalRibbonPoint circleCurve (circleRibbonNormal (1 : ℤ)) a) :=
  by simpa using centerlineHelicityGaussSelf_circleRibbonPair 1 (fun _ : Fin 2 => 1)

/-- Rescaled with unit circulations: `-1/2` plus a quarter of the offset's writhe. -/
example : ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
    centerlineHelicityGaussSelf (fun _ : Fin 2 => 1)
        (ribbonPairFilaments circleCurve (circleRibbonNormal (1 : ℤ)) a) / ((2 : ℝ) * 1) ^ 2
      = -1 / 2 + gaussWrithe (normalRibbonPoint circleCurve (circleRibbonNormal (1 : ℤ)) a) / 4 :=
  by simpa using div_sq_totalCirculation_circleRibbonPair 1 1 (by norm_num)

/-- The bundle satisfies the thin-tube decomposition with the common frame writhe zero
and twist `-1` in both directions. -/
example : ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
    LinkTwistSplit
      (fun i j => gaussLinking (ribbonPairFilaments circleCurve (circleRibbonNormal (1 : ℤ)) a i)
        (ribbonPairFilaments circleCurve (circleRibbonNormal (1 : ℤ)) a j))
      (fun _ _ => -1) (fun _ _ => 0) := by
  obtain ⟨ε, hε, h⟩ := (circleRibbon 1).linkTwistSplit_ribbonPair
  refine ⟨ε, hε, fun a ha haε i j hij => ?_⟩
  have hl : gaussLinking (ribbonPairFilaments circleCurve (circleRibbonNormal (1 : ℤ)) a i)
      (ribbonPairFilaments circleCurve (circleRibbonNormal (1 : ℤ)) a j)
      = ribbonTwist circleCurve (circleRibbonNormal (1 : ℤ)) + gaussWrithe circleCurve :=
    h a ha haε i j hij
  show gaussLinking (ribbonPairFilaments circleCurve (circleRibbonNormal (1 : ℤ)) a i)
    (ribbonPairFilaments circleCurve (circleRibbonNormal (1 : ℤ)) a j) = -1 + 0
  rw [hl, gaussWrithe_circleCurve_eq_zero, ribbonTwist_circle_eq]
  norm_num

/-! ### The dynamical reading -/

/-- A stationary bundle with average writhe one and vanishing twist: the twist term tends
to zero, so the rescaled helicity converges to the initial average writhe. -/
example : Tendsto (fun _t : ℝ => centerlineHelicity (fun _ : Fin 2 => (1 : ℝ))
      (fun i j => if i = j then (0 : ℝ) else 1) (fun _ => 1) / ((2 : ℝ) * 1) ^ 2) atTop
      (𝓝 1) := by
  have hwr : Tendsto (fun _t : ℝ => averageWrithe ((fun _ (_ : Fin 2) => (1 : ℝ)) _t)) atTop
      (𝓝 1) := by
    apply tendsto_const_nhds_iff.mpr
    norm_num [averageWrithe]
  have htw : Tendsto (fun _t : ℝ => (1 / ((2 : ℕ) : ℝ) ^ 2)
      * offDiagonalPairSum ((fun _ (_ _ : Fin 2) => (0 : ℝ)) _t)) atTop (𝓝 0) := by
    apply tendsto_const_nhds_iff.mpr
    simp [offDiagonalPairSum]
  have h := (tendsto_div_sq_totalCirculation_iff_tendsto_twist (n := 2) (by norm_num) 1
    (by norm_num) (fun _ i j => if i = j then (0 : ℝ) else 1) (fun _ _ _ => 0) (fun _ _ => 1)
    (by
      intro t i j hij
      dsimp only
      split_ifs with hc
      · exact absurd hc hij
      · ring) (W₀ := 1) hwr).mpr htw
  exact h

/-- A constant twist term `1/2` does not tend to zero. -/
example : ¬ Tendsto (fun _t : ℝ => (1 / (2 : ℝ) ^ 2) * offDiagonalPairSum
      (fun _i _j : Fin 2 => (1 : ℝ))) atTop (𝓝 0) := by
  intro h
  have hsum : offDiagonalPairSum (fun _i _j : Fin 2 => (1 : ℝ)) = 2 := by
    norm_num [offDiagonalPairSum, Fin.sum_univ_two]
  rw [hsum] at h
  have h1 : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    exact h.congr' (Filter.Eventually.of_forall fun _ => by norm_num)
  have h2 := h1 (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have h3 : Filter.Eventually (fun _ : ℝ => (1 / 2 : ℝ) < 1 / 4) atTop := h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h3
  have := hN N (le_refl N)
  norm_num at this

/-- By the equivalence, the rescaled helicity of the bundle with unit twist and unit
writhe, constantly `3/2`, does not converge to the average writhe `1`. -/
example : ¬ Tendsto (fun _t : ℝ => centerlineHelicity (fun _ : Fin 2 => (1 : ℝ))
      (fun i j => if i = j then (0 : ℝ) else 2) (fun _ => 1) / ((2 : ℝ) * 1) ^ 2) atTop
      (𝓝 1) := by
  intro h
  have hwr : Tendsto (fun _t : ℝ => averageWrithe ((fun _ (_ : Fin 2) => (1 : ℝ)) _t)) atTop
      (𝓝 1) := by
    apply tendsto_const_nhds_iff.mpr
    norm_num [averageWrithe]
  have hsplit0 : LinkTwistSplit (fun _i _j : Fin 2 => if _i = _j then (0 : ℝ) else 2)
      (fun _i _j : Fin 2 => 1) (fun i _ : Fin 2 => (1 : ℝ)) := by
    intro i j hij
    dsimp only
    split_ifs with hc
    · exact absurd hc hij
    · ring
  have h' := (tendsto_div_sq_totalCirculation_iff_tendsto_twist (n := 2) (by norm_num) 1
    (by norm_num) (fun _ i j => if i = j then (0 : ℝ) else 2) (fun _ _ _ => 1) (fun _ _ => 1)
    (fun _ => hsplit0) (W₀ := 1) hwr).mp h
  have h1 : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    exact h'.congr' (Filter.Eventually.of_forall fun _ => by
      norm_num [offDiagonalPairSum, Fin.sum_univ_two])
  have h2 := h1 (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have h3 : Filter.Eventually (fun _ : ℝ => (1 / 2 : ℝ) < 1 / 4) atTop := h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h3
  have := hN N (le_refl N)
  norm_num at this

/-- The rescaled helicity of that bundle is indeed constantly `3/2`. -/
example : centerlineHelicity (fun _ : Fin 2 => (1 : ℝ))
      (fun i j => if i = j then (0 : ℝ) else 2) (fun _ => 1) / ((2 : ℝ) * 1) ^ 2 = 3 / 2 := by
  norm_num [centerlineHelicity, linkingPart, writhePart, Fin.sum_univ_two]

/-! ### Axioms of the key results -/

#print axioms centerlineHelicity_eq_twist_total_writhe_dispersion
#print axioms centerlineHelicity_eq_of_frameWrithe_eq_writhe
#print axioms centerlineHelicity_eq_of_frameWrithe_eq_reference_writhe
#print axioms centerlineHelicity_eq_of_frameWrithe_const
#print axioms div_sq_totalCirculation_eq_of_frameWrithe_eq_writhe
#print axioms div_sq_totalCirculation_const_eq_twist_add_averageWrithe
#print axioms div_sq_totalCirculation_const_eq_printed
#print axioms tendsto_div_sq_totalCirculation_iff_tendsto_twist
#print axioms centerlineHelicityGaussSelf_hopfPair
#print axioms div_sq_totalCirculation_hopfPair
#print axioms NormalRibbon.linkTwistSplit_ribbonPair
#print axioms NormalRibbon.centerlineHelicityGaussSelf_ribbonPair
#print axioms circleRibbon_gaussLinking_offset
#print axioms centerlineHelicityGaussSelf_circleRibbonPair
#print axioms div_sq_totalCirculation_circleRibbonPair
