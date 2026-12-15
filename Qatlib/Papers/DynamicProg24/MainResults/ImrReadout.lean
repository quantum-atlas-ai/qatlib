/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.TensorRegisters.SwapReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The measured zero branch of interferential mixedness reduction

The IMR word in [DynamicProg24], Lemma 10, Eqs. (S41)–(S45) applies
Hadamard, controlled swap, and Hadamard to two copies with a fresh ancilla.
In the eigenbasis of the two inputs, conditioning on ancilla zero and
discarding the second input yields the diagonal weights proved below.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Foundations.TensorRegisters

namespace Qatlib.Papers.DynamicProg24.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The computational basis vector supported at one data-register index. -/
def imrBasis (i : I) : I → ℂ := fun a => if a = i then 1 else 0

/-- The unnormalized zero-ancilla weight for first-register outcome `a`
and basis-vector inputs `i` and `j`, with the second register discarded. -/
def imrPairWeight (i j a : I) : ℝ :=
  ∑ b : I, Complex.normSq
    ((SwapReadout.circuit *ᵥ SwapReadout.input (imrBasis i) (imrBasis j)) (false, (a, b)))

/-- The actual swap circuit returns equal data indices with weight one.
For distinct inputs the two exchange orders each have weight one quarter. -/
theorem imr_pair_weight (i j a : I) :
    imrPairWeight i j a =
      (1 / 4 : ℝ) * ((if a = i then 1 else 0) + (if a = j then 1 else 0) +
        2 * (if i = j ∧ a = i then 1 else 0)) := by
  have single (r : ℂ) (k : I) :
      (∑ b : I, Complex.normSq (if b = k then r else 0)) = Complex.normSq r := by
    rw [Fintype.sum_eq_single k]
    · simp
    · intro b hb
      simp [hb]
  unfold imrPairWeight
  simp only [SwapReadout.circuit_output, Bool.false_eq_true, ↓reduceIte]
  by_cases hij : i = j
  · subst j
    by_cases hai : a = i
    · subst a
      have amplitude (b : I) : (1 / 2 : ℂ) *
          (imrBasis i i * imrBasis i b + imrBasis i b * imrBasis i i) =
          if b = i then 1 else 0 := by
        by_cases h : b = i <;> norm_num [imrBasis, h]
      simp_rw [amplitude, single]
      norm_num
    · simp [imrBasis, hai]
  · by_cases hai : a = i
    · subst a
      have amplitude (b : I) : (1 / 2 : ℂ) *
          (imrBasis i i * imrBasis j b + imrBasis i b * imrBasis j i) =
          if b = j then 1 / 2 else 0 := by
        by_cases h : b = j <;> simp [imrBasis, hij, h]
      simp_rw [amplitude, single]
      norm_num [hij, Complex.normSq_apply]
    · by_cases haj : a = j
      · subst a
        have amplitude (b : I) : (1 / 2 : ℂ) *
            (imrBasis i j * imrBasis j b + imrBasis i b * imrBasis j j) =
            if b = i then 1 / 2 else 0 := by
          by_cases h : b = i <;> simp [imrBasis, hai, h]
        simp_rw [amplitude, single]
        norm_num [hij, hai, Complex.normSq_apply]
      · simp [imrBasis, hij, hai, haj]

/-- The unnormalized first-register weights from two independent diagonal copies,
measuring the ancilla and retaining the zero branch of the implemented word. -/
def imrWeights (weight : I → ℝ) (a : I) : ℝ :=
  ∑ i, ∑ j, weight i * weight j * imrPairWeight i j a

/-- Equation (S44) specialized to the common eigenbasis of the two copies:
the ancilla-zero first-register weight is half the sum of the original
eigenweight and its square. -/
theorem imr_weight (weight : I → ℝ) (hweight : (∑ i, weight i) = 1) (a : I) :
    imrWeights weight a = (weight a + (weight a)^2) / 2 := by
  have left (i : I) :
      (∑ j, weight i * weight j * (if a = i then 1 else 0)) = (if a = i then weight i else 0) := by
    by_cases h : a = i
    · simp [h, ← Finset.mul_sum, hweight]
    · simp [h]
  have right (i : I) :
      (∑ j, weight i * weight j * (if a = j then 1 else 0)) = weight i * weight a := by
    rw [Fintype.sum_eq_single a]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  have diagonal (i : I) :
      (∑ j, weight i * weight j * (if i = j ∧ a = i then 1 else 0)) =
        (if a = i then (weight i)^2 else 0) := by
    rw [Fintype.sum_eq_single i]
    · by_cases h : a = i <;> simp [h, pow_two]
    · intro b hb
      simp [Ne.symm hb]
  have row (i : I) :
      (∑ j, weight i * weight j * imrPairWeight i j a) =
        (1 / 4 : ℝ) * ((if a = i then weight i else 0) + weight i * weight a +
          2 * (if a = i then (weight i)^2 else 0)) := by
    calc
      (∑ j, weight i * weight j * imrPairWeight i j a) =
          ∑ j, (1 / 4 : ℝ) * (weight i * weight j * (if a = i then 1 else 0) +
            weight i * weight j * (if a = j then 1 else 0) +
            2 * (weight i * weight j * (if i = j ∧ a = i then 1 else 0))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [imr_pair_weight]
        ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          left, right, diagonal]
  have sum_single (f : I → ℝ) : (∑ i, if a = i then f i else 0) = f a := by
    rw [Fintype.sum_eq_single a]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  unfold imrWeights
  simp_rw [row]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_single, sum_single, ← Finset.sum_mul, hweight, one_mul]
  ring

/-- The zero-ancilla success probability of the measured word is
`(1 + ∑ i, weight i ^ 2) / 2`, from Eq. (S43). -/
theorem imr_success (weight : I → ℝ) (hweight : (∑ i, weight i) = 1) :
    ∑ a, imrWeights weight a = (1 + ∑ a, (weight a)^2) / 2 := by
  simp_rw [imr_weight weight hweight, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, hweight]

/-- Conditioning on the successful ancilla-zero measurement gives the
renormalized eigenweights in Eq. (S45). -/
theorem imr_conditioned (weight : I → ℝ) (hw : (∑ i, weight i) = 1) (a : I) :
    imrWeights weight a / (∑ j, imrWeights weight j) =
      (weight a + (weight a)^2) / (1 + ∑ j, (weight j)^2) := by
  rw [imr_success weight hw, imr_weight weight hw]
  have hpos : 0 < 1 + ∑ j, (weight j)^2 := by positivity
  field_simp

end Qatlib.Papers.DynamicProg24.MainResults
