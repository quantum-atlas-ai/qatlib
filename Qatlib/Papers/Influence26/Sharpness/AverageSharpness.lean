/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.VarianceExponent
import Mathlib.Tactic

/-!
# Optimal rows and the exact variance loss on a sign average

[Turturean2026], §9.2. Every coordinate constrains its own row entry at every input.
The two analytic bounds from Theorems 7.10 and 8.3 can therefore be evaluated with
both the optimal row budget and the actual total mean increment.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness

open scoped BigOperators
open InfluenceBound (Cube flipSet variance meanAbsIncr inflR)
open InfluenceBound.Bridge (dict)

/-- Flipping any set changes the sign average by at most the row of constant weight 2/n. -/
theorem averageSign_block_increment {n : ℕ} (x : Cube (Fin n)) (S : Finset (Fin n)) :
    |averageSign n x - averageSign n (flipSet x S)| ≤ ∑ _j ∈ S, (2:ℝ)/n := by
  let z (j : Fin n) := (1:ℝ)/n * dict j x - (1:ℝ)/n * dict j (flipSet x S)
  have hsum : (∑ j, z j) = ∑ j ∈ S, z j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    simp [z,dict,flipSet,hj]
  have he (i : Fin n) (hi : i ∈ S) : |z i| = (2:ℝ)/n := by
    have hdiff : |dict i x - dict i (flipSet x S)| = 2 := by
      cases h : x i <;> norm_num [dict,flipSet,hi,h]
    dsimp only [z]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/n), hdiff]
    ring
  unfold averageSign signSum
  rw [← Finset.sum_sub_distrib]
  change |∑ j, z j| ≤ _
  rw [hsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (le_of_eq (Finset.sum_congr rfl (fun i hi => he i hi)))

/-- The constant row has cost exactly two. Every competing row at the same arbitrary
input pays at least 2/n in each coordinate, and so has total cost at least two. -/
theorem averageSign_optimal_row {n : ℕ} (hn : 0 < n) (x : Cube (Fin n)) :
    (∀ _i : Fin n, 0 ≤ (2:ℝ)/n) ∧
    (∀ S : Finset (Fin n), |averageSign n x - averageSign n (flipSet x S)| ≤
      ∑ _j ∈ S, (2:ℝ)/n) ∧
    (∑ _i : Fin n, (2:ℝ)/n) = 2 ∧
    ∀ a : Fin n → ℝ, (∀ S : Finset (Fin n), |averageSign n x - averageSign n (flipSet x S)| ≤
        ∑ j ∈ S, a j) → (∀ j, (2:ℝ)/n ≤ a j) ∧ 2 ≤ ∑ j, a j := by
  have hne : (n:ℝ) ≠ 0 := by positivity
  have hc : (∑ _i : Fin n, (2:ℝ)/n) = 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨fun _ => by positivity, averageSign_block_increment x, hc, ?_⟩
  intro a ha
  have hj (j : Fin n) : (2:ℝ)/n ≤ a j := by
    have h := ha {j}
    have e : |averageSign n x - averageSign n (flipSet x {j})| = 2/(n:ℝ) := by
      rw [averageSign, signSum_sub_flip, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*((1:ℝ)/n))]
      have hab : |dict j x| = 1 := by cases b : x j <;> simp [dict,b]
      rw [hab,mul_one]
      ring
    simpa only [e,Finset.sum_singleton] using h
  exact ⟨hj, hc.symm.le.trans (Finset.sum_le_sum (fun j _ => hj j))⟩

/-- At the optimal row cost K=2, Theorem 7.10 yields exactly 1/(24 n √n)
and Theorem 8.3 yields exactly √15/(1000 n² √n). Every actual increment and every
actual influence exceed their respective lower bounds by the displayed exact factors. -/
theorem averageSign_exact_row_losses {n : ℕ} (hn : 0 < n) (j : Fin n) :
    let f := averageSign n
    let V := variance f
    let L := ∑ k, meanAbsIncr f k
    let A := V * Real.sqrt V / (6 * (2:ℝ)^2)
    let B := Real.sqrt 15 / 125 * (V^2 * Real.sqrt V) / (L * (2:ℝ)^2)
    A = 1 / (24 * n * Real.sqrt n) ∧
    B = Real.sqrt 15 / (1000 * (n:ℝ)^2 * Real.sqrt n) ∧
    meanAbsIncr f j = (48 * Real.sqrt n) * A ∧
    inflR f j = ((1000 / Real.sqrt 15) * Real.sqrt n) * B := by
  obtain ⟨hv, hi⟩ := equal_weight_affine_sharpness hn j
  have he : (fun x : Cube (Fin n) => (0:ℝ) + signSum (fun _ => (1:ℝ)/n) x)
      = averageSign n := by funext; simp [averageSign]
  change variance _ = _ at hv
  rw [he] at hv hi
  have hne : (n:ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (n:ℝ) ≠ 0 := by positivity
  have hs15 : Real.sqrt 15 ≠ 0 := by positivity
  dsimp only
  rw [hv, averageSign_total_increment hn, averageSign_increment hn j, hi]
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hne,hs,hs15] <;> ring

end Qatlib.Papers.Influence26.Sharpness
