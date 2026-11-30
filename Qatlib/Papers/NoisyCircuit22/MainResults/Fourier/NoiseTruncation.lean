/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoisyCircuit22.MainResults.SourceModel.FourierData
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

/-!
# Expected Fourier truncation error

[AharonovEtAl2022Noisy], Section 3.1, equations (26)–(29), bounds the squared
full ℓ₁ distance between the noisy output and its low-weight approximation.
Circuit averaging removes cross terms by path orthogonality, and the output
symmetry from equation (14) lets one use the Fourier weights at a single output.
The truncation may be signed. No normalization or sampling guarantee is assumed.

[Fixed preprint](https://arxiv.org/pdf/2211.03999v1#page=13)
-/

@[expose] public section

open Finset
open Qatlib.Papers.NoisyCircuit22.MainResults.SourceModel

namespace Qatlib.Papers.NoisyCircuit22.MainResults.Fourier

variable {Ω Path : Type*} [Fintype Path]

/-- The noisy output expansion with one retention factor per nonidentity path location. -/
noncomputable def noisyOutput {n : ℕ} (f : Ω → Path → (Fin n → Bool) → ℝ)
    (weight : Path → ℕ) (r : ℝ) (C : Ω) (x : Fin n → Bool) : ℝ :=
  ∑ s, r ^ weight s * f C s x

/-- Equation (27), the low-weight signed approximation to the noisy output. -/
noncomputable def truncatedOutput {n : ℕ} (f : Ω → Path → (Fin n → Bool) → ℝ)
    (weight : Path → ℕ) (r : ℝ) (cutoff : ℕ) (C : Ω) (x : Fin n → Bool) : ℝ :=
  ∑ s ∈ univ.filter (fun s => weight s ≤ cutoff), r ^ weight s * f C s x

/-- The full ℓ₁ distance in equation (26), allowing a signed approximation. -/
noncomputable def truncationError {n : ℕ} (f : Ω → Path → (Fin n → Bool) → ℝ)
    (weight : Path → ℕ) (r : ℝ) (cutoff : ℕ) (C : Ω) : ℝ :=
  ∑ x, |noisyOutput f weight r C x - truncatedOutput f weight r cutoff C x|

/-- The discarded Fourier paths give the entrywise difference of the two outputs. -/
theorem noisyOutput_sub_truncatedOutput {n : ℕ} (f : Ω → Path → (Fin n → Bool) → ℝ)
    (weight : Path → ℕ) (r : ℝ) (cutoff : ℕ) (C : Ω) (x : Fin n → Bool) :
    noisyOutput f weight r C x - truncatedOutput f weight r cutoff C x =
      ∑ s ∈ univ.filter (fun s => cutoff < weight s), r ^ weight s * f C s x := by
  unfold noisyOutput truncatedOutput
  rw [← sum_filter_add_sum_filter_not _ (fun s => weight s ≤ cutoff)]
  simp only [not_le, add_sub_cancel_left]

/-- A nonnegative expectation, expressed as the linear functional model used for
the Fourier calculation. -/
def IsPositiveExpectation (E : Expectation Ω) : Prop :=
  ∀ g : Ω → ℝ, (∀ C, 0 ≤ g C) → 0 ≤ E g

/-- Circuit averaging removes the cross terms of the discarded paths, even
after each coefficient is multiplied by its noise retention factor. -/
theorem discarded_second_moment {n : ℕ} (E : Expectation Ω)
    (f : Ω → Path → (Fin n → Bool) → ℝ) (weight : Path → ℕ) (r : ℝ)
    (cutoff : ℕ) (x : Fin n → Bool) (horth : Orthogonality E (fun C s => f C s x)) :
    E (fun C => (noisyOutput f weight r C x - truncatedOutput f weight r cutoff C x) ^ 2) =
      ∑ s ∈ univ.filter (fun s => cutoff < weight s),
        r ^ (2 * weight s) * E (fun C => (f C s x) ^ 2) := by
  have hscaled : Orthogonality E (fun C s => r ^ weight s * f C s x) := by
    intro s t hst
    have h : (fun C => (r ^ weight s * f C s x) * (r ^ weight t * f C t x)) =
        (r ^ weight s * r ^ weight t) • (fun C => f C s x * f C t x) := by
      funext C
      change r ^ weight s * f C s x * (r ^ weight t * f C t x) =
        (r ^ weight s * r ^ weight t) * (f C s x * f C t x)
      ring
    rw [h, map_smul, horth s t hst, smul_zero]
  simp_rw [noisyOutput_sub_truncatedOutput]
  rw [inner_sq_expansion E _ hscaled]
  apply sum_congr rfl
  intro s _
  have h : (fun C => (r ^ weight s * f C s x) ^ 2) =
      (r ^ (2 * weight s)) • (fun C => (f C s x) ^ 2) := by
    funext C
    change (r ^ weight s * f C s x) ^ 2 = r ^ (2 * weight s) * (f C s x) ^ 2
    rw [mul_pow, Nat.mul_comm 2, pow_mul]
  rw [h, map_smul, smul_eq_mul]

/-- Equation (28). The expected squared ℓ₁ error is bounded by the attenuated
Fourier weight above the cutoff. Orthogonality is used at each output, and
the per-path second moments agree with those at the reference output. -/
theorem expected_truncationError_sq_le {n : ℕ} (E : Expectation Ω)
    (f : Ω → Path → (Fin n → Bool) → ℝ) (weight : Path → ℕ) (r : ℝ)
    (cutoff maxWeight : ℕ) (reference : Fin n → Bool)
    (hPos : IsPositiveExpectation E)
    (horth : ∀ x, Orthogonality E (fun C s => f C s x))
    (hsym : ∀ x s, E (fun C => (f C s x) ^ 2) = E (fun C => (f C s reference) ^ 2))
    (hWeight : ∀ s, weight s ≤ maxWeight) :
    E (fun C => truncationError f weight r cutoff C ^ 2) ≤
      ∑ k ∈ Ico (cutoff + 1) (maxWeight + 1),
        r ^ (2 * k) * FourierWeight n E (fun C s => f C s reference) weight k := by
  let diff (C : Ω) (x : Fin n → Bool) :=
    noisyOutput f weight r C x - truncatedOutput f weight r cutoff C x
  have hcard : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  have hCS (C : Ω) :
      truncationError f weight r cutoff C ^ 2 ≤
        ((2 : ℝ) ^ n) * ∑ x, diff C x ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun x => (1 : ℝ)) (fun x => |diff C x|)
    simpa [truncationError, diff, hcard] using h
  have hMon : E (fun C => truncationError f weight r cutoff C ^ 2) ≤
      E ((2 : ℝ) ^ n • ∑ x, fun C => diff C x ^ 2) := by
    apply sub_nonneg.mp
    rw [← map_sub]
    apply hPos
    intro C
    simpa [Finset.sum_apply] using sub_nonneg.mpr (hCS C)
  have hRef (x : Fin n → Bool) :
      E (fun C => diff C x ^ 2) =
        ∑ s ∈ univ.filter (fun s => cutoff < weight s),
          r ^ (2 * weight s) * E (fun C => (f C s reference) ^ 2) := by
    change E (fun C => (noisyOutput f weight r C x - truncatedOutput f weight r cutoff C x)^2) = _
    rw [discarded_second_moment E f weight r cutoff x (horth x)]
    simp_rw [hsym x]
  refine hMon.trans_eq ?_
  simp_rw [map_smul, smul_eq_mul, map_sum, hRef, sum_const, hcard, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul]
  let tail := univ.filter (fun s => cutoff < weight s)
  let degree := Ico (cutoff + 1) (maxWeight + 1)
  let moment (s : Path) := E (fun C => (f C s reference) ^ 2)
  have hMaps : ∀ s ∈ tail, weight s ∈ degree := by
    intro s hs
    exact mem_Ico.mpr ⟨Nat.succ_le_of_lt (mem_filter.mp hs).2, Nat.lt_succ_of_le (hWeight s)⟩
  have hFiber (k : ℕ) (hk : k ∈ degree) :
      tail.filter (fun s => weight s = k) = univ.filter (fun s => weight s = k) := by
    ext s
    have hCut : cutoff < k := (mem_Ico.mp hk).1
    simp only [tail, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hCut, h⟩⟩
  change (2 : ℝ) ^ (2 * n) * (∑ s ∈ tail, r ^ (2 * weight s) * moment s) = _
  rw [← sum_fiberwise_of_maps_to hMaps (fun s => r ^ (2 * weight s) * moment s), mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [hFiber k hk]
  have hconst :
      (∑ s ∈ univ.filter (fun s => weight s = k), r ^ (2 * weight s) * moment s) =
        ∑ s ∈ univ.filter (fun s => weight s = k), r ^ (2 * k) * moment s := by
    apply sum_congr rfl
    intro s hs
    rw [(mem_filter.mp hs).2]
  rw [hconst, ← mul_sum]
  unfold FourierWeight moment
  ring

/-- Equation (29), with a bound on the total discarded weight kept explicit.
Because retained noise is in `[0,1]`, every discarded power is bounded by the
first discarded power, which in turn is bounded by its exponential envelope. -/
theorem expected_truncationError_sq_le_exp {n : ℕ} (E : Expectation Ω)
    (f : Ω → Path → (Fin n → Bool) → ℝ) (weight : Path → ℕ)
    (gamma budget : ℝ) (cutoff maxWeight : ℕ) (reference : Fin n → Bool)
    (hGamma : gamma ∈ Set.Icc (0 : ℝ) 1) (hPos : IsPositiveExpectation E)
    (horth : ∀ x, Orthogonality E (fun C s => f C s x))
    (hsym : ∀ x s, E (fun C => (f C s x) ^ 2) = E (fun C => (f C s reference) ^ 2))
    (hWeight : ∀ s, weight s ≤ maxWeight)
    (hBudget : ∑ k ∈ Ico (cutoff + 1) (maxWeight + 1),
      FourierWeight n E (fun C s => f C s reference) weight k ≤ budget) :
    E (fun C => truncationError f weight (1 - gamma) cutoff C ^ 2) ≤
      Real.exp (-((2 * (cutoff + 1) : ℕ) : ℝ) * gamma) * budget := by
  have hR : 0 ≤ 1 - gamma := sub_nonneg.mpr hGamma.2
  have hR1 : 1 - gamma ≤ 1 := sub_le_self 1 hGamma.1
  refine (expected_truncationError_sq_le E f weight (1 - gamma) cutoff maxWeight reference
    hPos horth hsym hWeight).trans ?_
  calc
    _ ≤ ∑ k ∈ Ico (cutoff + 1) (maxWeight + 1),
          Real.exp (-((2 * (cutoff + 1) : ℕ) : ℝ) * gamma) *
            FourierWeight n E (fun C s => f C s reference) weight k := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (by
        unfold FourierWeight
        exact mul_nonneg (by positivity) (sum_nonneg fun s _ => hPos _ fun C => sq_nonneg _))
      calc
        (1 - gamma) ^ (2 * k) ≤ (1 - gamma) ^ (2 * (cutoff + 1)) :=
          pow_le_pow_of_le_one hR hR1 (Nat.mul_le_mul_left 2 (mem_Ico.mp hk).1)
        _ ≤ Real.exp (-gamma) ^ (2 * (cutoff + 1)) :=
          pow_le_pow_left₀ hR (Real.one_sub_le_exp_neg gamma) _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hBudget (Real.exp_pos _).le

/-- Anti-concentration of the ideal output supplies the discarded-weight budget
in the exponential truncation bound. -/
theorem expected_truncationError_sq_le_of_antiConcentration {n : ℕ} (E : Expectation Ω)
    (f : Ω → Path → (Fin n → Bool) → ℝ) (weight : Path → ℕ)
    (gamma budget : ℝ) (cutoff maxWeight : ℕ) (reference : Fin n → Bool)
    (hGamma : gamma ∈ Set.Icc (0 : ℝ) 1) (hPos : IsPositiveExpectation E)
    (horth : ∀ x, Orthogonality E (fun C s => f C s x))
    (hsym : ∀ x s, E (fun C => (f C s x) ^ 2) = E (fun C => (f C s reference) ^ 2))
    (hWeight : ∀ s, weight s ≤ maxWeight)
    (hAC : (2 : ℝ) ^ n * ∑ x : Fin n → Bool,
      E (fun C => noisyOutput f weight 1 C x ^ 2) ≤ budget) :
    E (fun C => truncationError f weight (1 - gamma) cutoff C ^ 2) ≤
      Real.exp (-((2 * (cutoff + 1) : ℕ) : ℝ) * gamma) * budget := by
  have hSecondMoment (x : Fin n → Bool) : E (fun C => noisyOutput f weight 1 C x ^ 2) =
      ∑ s, E (fun C => (f C s reference) ^ 2) := by
    simp only [noisyOutput, one_pow, one_mul]
    rw [inner_sq_expansion E _ (horth x)]
    simp_rw [hsym x]
  have hCard : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  simp only [hSecondMoment, sum_const, hCard, nsmul_eq_mul] at hAC
  push_cast at hAC
  rw [← mul_assoc, ← pow_add, ← two_mul,
    sum_fourierWeight n E (fun C s => f C s reference) weight maxWeight hWeight] at hAC
  refine expected_truncationError_sq_le_exp E f weight gamma budget cutoff maxWeight reference
    hGamma hPos horth hsym hWeight ?_
  apply le_trans ?_ hAC
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_range.mpr (mem_Ico.mp hk).2
  · intro k _ _
    unfold FourierWeight
    exact mul_nonneg (by positivity) (sum_nonneg fun s _ => hPos _ fun C => sq_nonneg _)

end Qatlib.Papers.NoisyCircuit22.MainResults.Fourier
