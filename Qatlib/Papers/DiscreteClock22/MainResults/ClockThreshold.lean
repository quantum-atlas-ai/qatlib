/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockCutoff
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Threshold signs for the clock linear combination

The comparator in [DiscreteClock22], Eqs. (104)–(105) returns a constant sign
up to the rounded weight and alternating signs after it. At zero, the same
alternating signs cancel to within one quantization step.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

/-- The zeroth-indexed comparator sign. The first `m` signs are positive;
the subsequent signs alternate. -/
def thresholdSign (m l : ℕ) : ℝ := if l < m then 1 else (-1) ^ l

/-- The alternating tail adds a residual of magnitude at most one. -/
theorem threshold_sum (m K : ℕ) (hm : m ≤ K) :
    |(∑ l ∈ Finset.range K, thresholdSign m l) - (m : ℝ)| ≤ 1 := by
  have hp : (∑ l ∈ Finset.range m, thresholdSign m l) = (m : ℝ) := by
    calc
      _ = ∑ _l ∈ Finset.range m, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [thresholdSign, Finset.mem_range.mp hl]
      _ = _ := by simp
  have ht : (∑ l ∈ Finset.range (K - m), thresholdSign m (m + l)) =
      (-1 : ℝ) ^ m * ∑ l ∈ Finset.range (K - m), (-1 : ℝ) ^ l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [thresholdSign, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), pow_add]
  conv_lhs => rw [← Nat.add_sub_of_le hm, Finset.sum_range_add, hp, ht]
  rw [add_sub_cancel_left, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul]
  exact norm_sum_neg_one_pow_le (K - m)

/-- The sum of equally weighted comparator signs approximates a positive
weight `x` with error at most two quantization steps. The bound includes
rounding the threshold and the residual alternating sign. -/
theorem threshold_error {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (K : ℕ) (hK : x ≤ δ * (K : ℝ)) :
    |δ * (∑ l ∈ Finset.range K, thresholdSign ⌊x / δ⌋₊ l) - x| ≤ 2 * δ := by
  let m := ⌊x / δ⌋₊
  have hmK : m ≤ K := Nat.floor_le_of_le ((div_le_iff₀ hδ).mpr (by rwa [mul_comm]))
  have hfloor : (m : ℝ) ≤ x / δ := Nat.floor_le (div_nonneg hx hδ.le)
  have hrem : x / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : δ * (m : ℝ) ≤ x := by simpa [mul_comm] using (le_div_iff₀ hδ).mp hfloor
  have hu : x - δ * (m : ℝ) ≤ δ := by
    have hh := (div_lt_iff₀ hδ).mp hrem
    rw [add_mul] at hh
    linarith
  let S := ∑ l ∈ Finset.range K, thresholdSign m l
  have hs : |δ * S - δ * (m : ℝ)| ≤ δ := by
    rw [← mul_sub, abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (threshold_sum m K hmK) hδ.le).trans_eq (mul_one _)
  have hmid : |δ * (m : ℝ) - x| ≤ δ := by
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (abs_sub_le (δ * S) (δ * (m : ℝ)) x).trans
    ((add_le_add hs hmid).trans_eq (two_mul δ).symm)

/-- A signed clock eigenvalue admits the same approximation bound.
This is the coefficientwise guarantee for the retained modes in
[DiscreteClock22], Eq. (104). -/
theorem signed_thresh {δ x : ℝ} (hδ : 0 < δ)
    (K : ℕ) (hK : |x| ≤ δ * (K : ℝ)) :
    |δ * (∑ l ∈ Finset.range K,
        (if x < 0 then (-1 : ℝ) else 1) * thresholdSign ⌊|x| / δ⌋₊ l) - x| ≤ 2 * δ := by
  have h := threshold_error hδ (abs_nonneg x) K hK
  rw [← Finset.mul_sum]
  split
  · rename_i hneg
    rw [abs_of_neg hneg] at h
    rw [neg_one_mul, mul_neg, abs_of_neg hneg]
    have he (a : ℝ) : -a - x = -(a - -x) := by ring
    rw [he, abs_neg]
    exact h
  · rename_i hpos
    rw [abs_of_nonneg (le_of_not_gt hpos)] at h
    simpa only [abs_of_nonneg (le_of_not_gt hpos), one_mul] using h

/-- The shared sign count `K` suffices for every clock eigenvalue when
its quantization scale covers the `2πJ/T` bound. -/
theorem cutoff_round {N : ℕ} [NeZero N] (J K : ℕ) (k : ZMod N)
    {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (hK : 2 * Real.pi * (J : ℝ) / T ≤ δ * (K : ℝ)) :
    let weight := clockCutoff J (T / (N : ℝ)) k
    |δ * (∑ l ∈ Finset.range K, (if weight < 0 then (-1 : ℝ) else 1) *
      thresholdSign ⌊|weight| / δ⌋₊ l) - weight| ≤ 2 * δ :=
  signed_thresh hδ K ((cutoff_bound J k hT).trans hK)

/-- The comparator selects a diagonal sign gate in clock frequency space. -/
noncomputable def clockSignGate {N : ℕ} [NeZero N]
    (δ : ℝ) (weight : ZMod N → ℝ) (l : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.diagonal fun k => (((if weight k < 0 then (-1 : ℝ) else 1) *
    thresholdSign ⌊|weight k| / δ⌋₊ l : ℝ) : ℂ)

/-- Each selected frequency gate is unitary, including at a zero weight. -/
theorem clock_sign_unit {N : ℕ} [NeZero N] (δ : ℝ) (weight : ZMod N → ℝ) (l : ℕ) :
    clockSignGate δ weight l ∈ Matrix.unitaryGroup (ZMod N) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change clockSignGate δ weight l * (clockSignGate δ weight l)ᴴ = 1
  rw [clockSignGate, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  have hs (m : ℕ) : thresholdSign m l = 1 ∨ thresholdSign m l = -1 := by
    unfold thresholdSign
    split
    · exact Or.inl rfl
    · exact neg_one_pow_eq_or ℝ l
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rcases hs ⌊|weight k| / δ⌋₊ with h | h <;> rw [h] <;> split <;> norm_num

open scoped Matrix.Norms.L2Operator in
/-- Summing the actual diagonal comparator matrices approximates the
diagonal input table in operator norm, including zero and signed entries. -/
theorem clock_sign_error {N : ℕ} [NeZero N] (K : ℕ) (weight : ZMod N → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hK : ∀ j, |weight j| ≤ δ * (K : ℝ)) :
    ‖Matrix.diagonal (fun j => (weight j : ℂ)) -
      ∑ l : Fin K, (δ : ℂ) • clockSignGate δ weight l.val‖ ≤ 2 * δ := by
  let d (j : ZMod N) : ℝ := weight j - δ * ∑ l ∈ Finset.range K,
    (if weight j < 0 then (-1 : ℝ) else 1) * thresholdSign ⌊|weight j| / δ⌋₊ l
  have he : Matrix.diagonal (fun j => (weight j : ℂ)) -
      ∑ l : Fin K, (δ : ℂ) • clockSignGate δ weight l.val =
      Matrix.diagonal (fun j => (d j : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [d, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        clockSignGate, Matrix.diagonal_apply_eq, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_sum, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    · simp [clockSignGate, Matrix.sum_apply, Matrix.smul_apply, h]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * δ)).mpr
  intro j
  simpa only [d, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] using signed_thresh hδ K (hK j)

end Qatlib.Papers.DiscreteClock22.MainResults
