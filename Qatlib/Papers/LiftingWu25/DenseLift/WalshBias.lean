/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LiftingWu25.ProtocolSetup.HybridModel
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Bias of the inner-product gadget under independent inputs

[WuYangYao2025], Appendix A, proof of Lemma 2.9, bounds the Walsh coefficients
of the gadget output law using the pointwise density caps of its independent
inputs. This module proves the one-block estimate on the paper's Boolean
inner-product gadget, including the conversion from its Walsh coefficient
to the probability of either output bit.

[Fixed preprint](https://arxiv.org/html/2511.17227v2#A1)
-/

@[expose] public section

open Finset Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.LiftingWu25.ProtocolSetup

namespace Qatlib.Papers.LiftingWu25.DenseLift

/-- The sign of a Boolean output, so that the zero output has sign one. -/
def bitSign (a : Bool) : ℝ := if a then -1 else 1

/-- The real sign character of an element of `ZMod 2`. -/
private def paritySign (a : ZMod 2) : ℝ := if a = 1 then -1 else 1

/-- Addition modulo two multiplies the corresponding real signs. -/
private theorem paritySign_add (a c : ZMod 2) :
    paritySign (a + c) = paritySign a * paritySign c := by
  have hcases : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  have hzero : (0 : ZMod 2) ≠ 1 := by decide
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hcases a with rfl | rfl <;> rcases hcases c with rfl | rfl <;>
    simp [paritySign, hzero, htwo]

/-- A finite sum of bits modulo two maps to the product of their signs. -/
private theorem paritySign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    paritySign (∑ i ∈ s, f i) = ∏ i ∈ s, paritySign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (0 : ZMod 2) ≠ 1 := by decide
    simp [paritySign, hzero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, paritySign_add, ih]

variable {b : ℕ}

/-- The paper's modulo-two inner product has the coordinatewise Walsh sign. -/
private theorem gadget_sign_factor (x y : Lambda b) :
    bitSign (gadget x y) = ∏ i, bitSign (x i && y i) := by
  simp only [bitSign, gadget, decide_eq_true_eq]
  change paritySign (∑ i : Fin b, (if x i then (1 : ZMod 2) else 0) *
    (if y i then (1 : ZMod 2) else 0)) = _
  rw [paritySign_sum]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  have hzero : (0 : ZMod 2) ≠ 1 := by decide
  cases x i <;> cases y i <;> simp [paritySign, hzero]

/-- Summing a product of two Walsh columns yields the Boolean cube size on the diagonal
and zero off the diagonal. -/
private theorem gadget_sign_orthogonal (y z : Lambda b) :
    (∑ x, bitSign (gadget x y) * bitSign (gadget x z)) =
      if y = z then (2 : ℝ) ^ b else 0 := by
  classical
  simp_rw [gadget_sign_factor, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin b ↦ Bool)
    (f := fun i v ↦ bitSign (v && y i) * bitSign (v && z i))]
  have hcoord (i : Fin b) :
      (∑ v : Bool, bitSign (v && y i) * bitSign (v && z i)) =
        if y i = z i then (2 : ℝ) else 0 := by
    cases hy : y i <;> cases hz : z i <;> norm_num [Fintype.sum_bool, bitSign, hy, hz]
  simp_rw [hcoord]
  by_cases h : y = z
  · subst z
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Parseval's identity for the unnormalized Walsh transform of a single gadget block. -/
private theorem gadget_transform_sq_sum (q : Lambda b → ℝ) :
    (∑ x, (∑ y, q y * bitSign (gadget x y)) ^ 2) =
      (2 : ℝ) ^ b * ∑ y, (q y) ^ 2 := by
  classical
  calc
    _ = ∑ x : Lambda b, ∑ y : Lambda b, ∑ z : Lambda b,
        (q y * q z) * (bitSign (gadget x y) * bitSign (gadget x z)) := by
      simp only [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun x _ ↦
        Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun z _ ↦ ?_)))
      ring
    _ = ∑ y : Lambda b, ∑ z : Lambda b,
        (q y * q z) * ∑ x : Lambda b, bitSign (gadget x y) * bitSign (gadget x z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [gadget_sign_orthogonal]
      have hdiag (y : Lambda b) :
          (∑ z : Lambda b, (q y * q z) * (if y = z then (2 : ℝ) ^ b else 0)) =
            (2 : ℝ) ^ b * (q y) ^ 2 := by
        rw [Finset.sum_eq_single y]
        · simp only [ite_true]
          ring
        · intro z _ hz
          simp [Ne.symm hz]
        · simp
      simp only [hdiag, Finset.mul_sum]

/-- The Walsh coefficient of the output bit when the two gadget inputs are drawn
independently from `p` and `q`. -/
noncomputable def gadgetWalshBias (p q : FinDist (Lambda b)) : ℝ :=
  ∑ x, p.prob x * ∑ y, q.prob y * bitSign (gadget x y)

/-- The independent product-law probability of the gadget producing bit `z`. -/
noncomputable def gadgetOutcomeMass (p q : FinDist (Lambda b)) (z : Bool) : ℝ :=
  ∑ x, p.prob x * ∑ y, q.prob y * if gadget x y = z then 1 else 0

/-- Pointwise upper bounds on a normalized law also bound its squared mass. -/
private theorem sum_prob_sq_le_cap {α : Type*} [Fintype α] (p : FinDist α)
    {P : ℝ} (hp : ∀ x, p.prob x ≤ P) : (∑ x, (p.prob x) ^ 2) ≤ P := by
  calc
    _ ≤ ∑ x, P * p.prob x := by
      refine Finset.sum_le_sum (fun x _ ↦ ?_)
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hp x) (p.nonneg x)
    _ = P := by rw [← Finset.mul_sum, p.sum_one, mul_one]

/-- The squared Walsh coefficient is bounded by the cube size times the product
of pointwise density caps for the independent input laws. -/
theorem gadget_walsh_bias_sq_le_caps (p q : FinDist (Lambda b)) {P Q : ℝ}
    (hp : ∀ x, p.prob x ≤ P) (hq : ∀ y, q.prob y ≤ Q) :
    gadgetWalshBias p q ^ 2 ≤ (2 : ℝ) ^ b * P * Q := by
  have hP : 0 ≤ P := (p.nonneg (fun _ ↦ false)).trans (hp _)
  calc
    gadgetWalshBias p q ^ 2 ≤ (∑ x, (p.prob x) ^ 2) *
        ∑ x, (∑ y, q.prob y * bitSign (gadget x y)) ^ 2 := by
      unfold gadgetWalshBias
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p.prob
        (fun x ↦ ∑ y, q.prob y * bitSign (gadget x y))
    _ = (2 : ℝ) ^ b * (∑ x, (p.prob x) ^ 2) * ∑ y, (q.prob y) ^ 2 := by
      rw [gadget_transform_sq_sum]
      ring
    _ ≤ (2 : ℝ) ^ b * P * Q := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (sum_prob_sq_le_cap p hp) (by positivity))
        (sum_prob_sq_le_cap q hq) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) ?_
      exact mul_nonneg (by positivity) hP

/-- Averaging a half-shift under a normalized input law keeps the constant term. -/
private theorem expect_half_shift {α : Type*} [Fintype α] (p : FinDist α) (a : ℝ)
    (f : α → ℝ) :
    (∑ x, p.prob x * ((1 + a * f x) / 2)) =
      (1 + a * ∑ x, p.prob x * f x) / 2 := by
  calc
    _ = ∑ x, (p.prob x + a * (p.prob x * f x)) / 2 := by
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, p.sum_one, ← Finset.mul_sum]

/-- The two-point indicator expands as the half-shift of the product of the two signs. -/
private theorem bit_indicator_half_shift (a z : Bool) :
    (if a = z then (1 : ℝ) else 0) = (1 + bitSign z * bitSign a) / 2 := by
  cases a <;> cases z <;> norm_num [bitSign]

/-- The joint product-law sum converts the output indicator into its Walsh coefficient. -/
private theorem gadget_outcome_mass_half_shift (p q : FinDist (Lambda b)) (z : Bool) :
    gadgetOutcomeMass p q z = (1 + bitSign z * gadgetWalshBias p q) / 2 := by
  simp only [gadgetOutcomeMass, bit_indicator_half_shift, expect_half_shift, gadgetWalshBias]

/-- The output-zero probability is half of one plus the Walsh bias, and the output-one
probability is half of one minus the bias. -/
theorem gadget_outcome_mass_eq_half_shift (p q : FinDist (Lambda b)) (z : Bool) :
    gadgetOutcomeMass p q z =
      if z then (1 - gadgetWalshBias p q) / 2 else (1 + gadgetWalshBias p q) / 2 := by
  rw [gadget_outcome_mass_half_shift]
  cases z <;> simp [bitSign, sub_eq_add_neg]

/-- Either gadget output bit has probability within half the Walsh bias bound of
the uniform bit law. The hypotheses bound the actual input point masses. -/
theorem gadget_outcome_mass_deviation_le (p q : FinDist (Lambda b)) {P Q : ℝ}
    (hp : ∀ x, p.prob x ≤ P) (hq : ∀ y, q.prob y ≤ Q) (z : Bool) :
    |gadgetOutcomeMass p q z - 1 / 2| ≤ Real.sqrt ((2 : ℝ) ^ b * P * Q) / 2 := by
  have habs : |gadgetWalshBias p q| ≤ Real.sqrt ((2 : ℝ) ^ b * P * Q) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (gadget_walsh_bias_sq_le_caps p q hp hq)
  have hsign : |bitSign z| = 1 := by cases z <;> norm_num [bitSign]
  rw [gadget_outcome_mass_half_shift,
    show (1 + bitSign z * gadgetWalshBias p q) / 2 - 1 / 2 =
      (bitSign z * gadgetWalshBias p q) / 2 by ring,
    abs_div, abs_mul, hsign, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right habs (by norm_num)

end Qatlib.Papers.LiftingWu25.DenseLift
