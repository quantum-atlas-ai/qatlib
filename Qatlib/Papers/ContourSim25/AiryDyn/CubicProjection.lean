/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cubic root-of-unity projection for the Airy propagator

[WangEtAl2026], §VI.C and Appendix F, project the Airy series by averaging
evaluations on the three rotations of an argument. The degree filter holds in
any complex algebra. When the argument cubes to `A`, the retained terms depend
only on `A`. The infinite-series identity assumes convergence at the three
arguments. Growth and contour estimates are separate.

<https://arxiv.org/pdf/2511.10267v3#page=42>
-/

namespace Qatlib.Papers.ContourSim25.AiryDyn

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- The cubic character sum vanishes away from degrees divisible by three. -/
private theorem cubic_character_sum {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (k : ℕ) :
    1 + ω ^ k + (ω ^ 2) ^ k = if 3 ∣ k then 3 else 0 := by
  rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
  by_cases hk : 3 ∣ k
  · rw [ite_eq_left hk, (hω.pow_eq_one_iff_dvd k).2 hk]
    norm_num
  · rw [ite_eq_right hk]
    have hz : ω ^ k ≠ 1 := fun h => hk ((hω.pow_eq_one_iff_dvd k).1 h)
    have hc : (ω ^ k) ^ 3 = 1 := by
      rw [← pow_mul, Nat.mul_comm k 3, pow_mul, hω.pow_eq_one, one_pow]
    have hprod : (ω ^ k - 1) * (1 + ω ^ k + (ω ^ k) ^ 2) = 0 := by
      linear_combination hc
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hz)

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- On a monomial, the averaged rotations select a power of the cube of the argument. -/
private theorem cubic_average_term {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (X B : A) (hX : X ^ 3 = B) (a : ℂ) (k : ℕ) :
    (1 / 3 : ℂ) • (a • X ^ k + a • (ω • X) ^ k + a • ((ω ^ 2) • X) ^ k) =
      if 3 ∣ k then a • B ^ (k / 3) else 0 := by
  rw [smul_pow, smul_pow, smul_smul a, smul_smul a, ← add_smul, ← add_smul, smul_smul]
  rw [show a + a * ω ^ k + a * (ω ^ 2) ^ k = a * (1 + ω ^ k + (ω ^ 2) ^ k) by ring,
    cubic_character_sum hω]
  by_cases hk : 3 ∣ k
  · simp only [ite_eq_left hk]
    obtain ⟨j, rfl⟩ := hk
    rw [show (1 / 3 : ℂ) * (a * 3) = a by ring,
      show 3 * j / 3 = j by omega, pow_mul, hX]
  · simp [hk]

/-- The cubic average of any finite Taylor truncation depends only on the cube of its argument. -/
theorem cubic_average_truncation {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (X B : A) (hX : X ^ 3 = B) (c : ℕ → ℂ) (n : ℕ) :
    (1 / 3 : ℂ) • ((∑ k ∈ Finset.range n, c k • X ^ k) +
      (∑ k ∈ Finset.range n, c k • (ω • X) ^ k) +
      (∑ k ∈ Finset.range n, c k • ((ω ^ 2) • X) ^ k)) =
      ∑ k ∈ Finset.range n, if 3 ∣ k then c k • B ^ (k / 3) else 0 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => cubic_average_term hω X B hX (c k) k

/-- The same coefficient selection holds for a power series summable at all three rotations. -/
theorem cubic_average_series [TopologicalSpace A] [T2Space A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul ℂ A] {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (X B : A) (hX : X ^ 3 = B) (c : ℕ → ℂ)
    (h0 : Summable fun k => c k • X ^ k)
    (h1 : Summable fun k => c k • (ω • X) ^ k)
    (h2 : Summable fun k => c k • ((ω ^ 2) • X) ^ k) :
    (1 / 3 : ℂ) • ((∑' k, c k • X ^ k) + (∑' k, c k • (ω • X) ^ k) +
      (∑' k, c k • ((ω ^ 2) • X) ^ k)) =
      ∑' k, if 3 ∣ k then c k • B ^ (k / 3) else 0 := by
  rw [← h0.tsum_add h1, ← (h0.add h1).tsum_add h2, ← ((h0.add h1).add h2).tsum_const_smul]
  exact tsum_congr (fun k => cubic_average_term hω X B hX (c k) k)

end Qatlib.Papers.ContourSim25.AiryDyn
