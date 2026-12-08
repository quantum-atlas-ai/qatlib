/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SortDistinct01.MainResults.ThresholdQuery
public import Qatlib.Papers.SortDistinct01.MainResults.TruncatedMatrix
import Mathlib.Tactic

/-!
# The matrix subscript in the ordered-search displacement sum

[HoyerNeerbekShi2001], Eq. (10), sums over positive separations strictly below N.
With the definition on p. 5 its matrix is therefore B of order N−1. Eqs. (15)
and the subsequent distinctness calculation use that order. Padding γ and δ by a
zero does not in general give equality with the matrix of order N.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.SortDistinct01.MainResults

open Qatlib.Papers.SortDistinct01.MainResults.QueryDefs
open Hilbert
open scoped BigOperators

/-- The finite displacement kernel for Eq. (10) is exactly the source matrix of
order N−1. In zero-based coordinates the retained entries satisfy i+j+1 ≤ N−1. -/
theorem separation_kernel (N : ℕ) (i j : Fin (N-1)) :
    orderedSearchMatrix (N-1) i j =
      if i.val+j.val+1 ≤ N-1 then ((i.val+j.val+1 : ℕ) : ℂ)⁻¹ else 0 := by
  simp only [orderedSearchMatrix]
  have hd : i.val+1+(j.val+1)-1 = i.val+j.val+1 := by omega
  simp only [hd, show (i.val+1+(j.val+1) ≤ N-1+1) ↔ i.val+j.val+1 ≤ N-1 by omega]

/-- Passing from Bₙ to the principal block of Bₙ₊₁ adds exactly one anti-diagonal. -/
theorem padded_kernel_difference {n : ℕ} (i j : Fin n) :
    orderedSearchMatrix (n+1) i.castSucc j.castSucc - orderedSearchMatrix n i j =
      if i.val + j.val = n then ((n+1 : ℕ) : ℂ)⁻¹ else 0 := by
  change (if i.val+1+(j.val+1) ≤ n+1+1 then _ else 0) -
    (if i.val+1+(j.val+1) ≤ n+1 then _ else 0) = _
  by_cases h : i.val + j.val = n
  · have he : i.val+1+(j.val+1)-1 = n+1 := by omega
    simp [h, he, show i.val+1+(j.val+1) ≤ n+1+1 by omega,
      show ¬ i.val+1+(j.val+1) ≤ n+1 by omega]
  · have he : (i.val+1+(j.val+1) ≤ n+1+1) ↔ i.val+1+(j.val+1) ≤ n+1 := by omega
    simp [he,h]

/-- For N=3 the upper two-by-two block of B₃ has one extra entry over B₂. This
identity includes the exterior factor two from Eq. (10). -/
theorem three_input_excess (g d : Fin 2 → ℝ) :
    2 * (∑ i : Fin 2, ∑ j : Fin 2,
       g i * (orderedSearchMatrix 3 i.castSucc j.castSucc).re * d j) -
    2 * (∑ i : Fin 2, ∑ j : Fin 2, g i * (orderedSearchMatrix 2 i j).re * d j) =
      2 / 3 * g 1 * d 1 := by
  norm_num [Fin.sum_univ_succ, orderedSearchMatrix, Fin.val_succ, Complex.inv_re, Complex.normSq]
  ring

/-- A normalized common starting state for three search inputs, with equal amplitudes
on addresses zero and one and zero amplitude at address two. -/
def twoAddressKet : QState 1 3 :=
  mkQ fun p => if p.2 = 2 then 0 else ((Real.sqrt 2 : ℂ)⁻¹)

private theorem ket_mass (i : Fin 3) : blockNormSq twoAddressKet i =
    if i = 2 then 0 else 1/2 := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hi : i = 2 <;>
    simp [twoAddressKet, blockNormSq, mkQ, hi, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, h]

/-- In the common starting state the two second displacement bins both have
squared mass one half. In particular the extra entry contributes strictly. -/
theorem common_start_second_bins :
    ‖twoAddressKet‖ = 1 ∧
    displacementMass (fun _ : Fin 3 => twoAddressKet) (.inl 1) = 1/2 ∧
    displacementMass (fun _ : Fin 3 => twoAddressKet) (.inr 1) = 1/2 := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have h : (∑ i, blockNormSq twoAddressKet i) = ‖twoAddressKet‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, blockNormSq]
    rw [← h]
    norm_num [ket_mass, Fin.sum_univ_succ, Fin.ext_iff]
  · have left : ∀ k i : Fin 3, queryDisplacement k i = .inl 1 ↔
          (k = 0 ∧ i = 1) ∨ (k = 1 ∧ i = 2) := by decide
    have right : ∀ k i : Fin 3, queryDisplacement k i = .inr 1 ↔
          k = 2 ∧ i = 0 := by decide
    constructor <;> norm_num [displacementMass, Fintype.sum_prod_type, left, right,
      ket_mass, Fin.sum_univ_succ]

/-- For the two-address common state, zero-extending the source displacement vectors
from length two to three adds exactly one third to Eq. (10)'s final expression. -/
theorem common_start_excess :
    let γ (i : Fin 2) := Real.sqrt (displacementMass (fun _ : Fin 3 => twoAddressKet) (.inl i.castSucc))
    let δ (i : Fin 2) := Real.sqrt (displacementMass (fun _ : Fin 3 => twoAddressKet) (.inr i.castSucc))
    2 * (∑ i : Fin 2, ∑ j : Fin 2,
      γ i * (orderedSearchMatrix 3 i.castSucc j.castSucc).re * δ j) -
    2 * (∑ i : Fin 2, ∑ j : Fin 2, γ i * (orderedSearchMatrix 2 i j).re * δ j) = 1/3 := by
  dsimp only
  rw [three_input_excess]
  change 2 / 3 * Real.sqrt (displacementMass _ (.inl (1 : Fin 3))) *
    Real.sqrt (displacementMass _ (.inr (1 : Fin 3))) = 1/3
  rw [common_start_second_bins.2.1, common_start_second_bins.2.2]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]

end Qatlib.Papers.SortDistinct01.MainResults
