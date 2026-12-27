/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.FullSimulation.SeventhOrder
public import Qatlib.Concepts.Linear.Access.BlockEncoding.Postselection

@[expose] public section

/-!
# Accumulation of the seventh-order transition on the all-success path

Use the three one-qubit terms of `SeventhOrder.hamiltonians`. Their sum is zero,
so exact evolution is the identity. Write `M` for the multiproduct with the
original coefficients from [ChildsWiebe2012], Definition 1, at time `1/r`.
Its seventh-order term has a nonzero off-diagonal entry. After `r` steps the
corresponding transition is of order `1/r^6`, even as the full matrix converges
to the identity. Thus it exceeds any fixed multiple of `1/r^8` for sufficiently
large `r`.

The argument uses a finite product estimate for the error after subtracting
the linear term from a matrix power. It precedes normalization and measurement.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, Eqs. (64)–(66).
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Papers.HamLCUSim12.MultiproductFormula
open Qatlib.Papers.HamLCUSim12.TaylorBounds
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.SeventhOrder

/-- Finite linearization at the identity. The second estimate controls
the higher powers of the one-step error simultaneously for all step counts
with `r * ‖M - 1‖ ≤ 1/2`. -/
theorem power_linearization {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Matrix I I ℂ) (r : ℕ) (h : (r : ℝ) * ‖M - 1‖ ≤ 1 / 2) :
    ‖M ^ r - 1‖ ≤ 2 * r * ‖M - 1‖ ∧
      ‖M ^ r - 1 - (r : ℝ) • (M - 1)‖ ≤ ((r : ℝ) * ‖M - 1‖) ^ 2 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have hn := norm_nonneg (M - 1)
    have hs : (n : ℝ) * ‖M - 1‖ ≤ 1 / 2 := by linarith
    obtain ⟨h₁, h₂⟩ := ih hs
    have hpow : ‖M ^ n‖ ≤ 2 := by
      have hb := norm_sub_le (M ^ n - 1) (-1)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at hb
      linarith
    constructor
    · rw [pow_succ, show M ^ n * M - 1 = M ^ n - 1 + M ^ n * (M - 1) by
        rw [mul_sub, mul_one]; abel]
      apply (norm_add_le _ _).trans
      have hb := (norm_mul_le (M ^ n) (M - 1)).trans (mul_le_mul_of_nonneg_right hpow hn)
      linarith
    · have he : M ^ (n + 1) - 1 - ((n : ℝ) + 1) • (M - 1) =
          M ^ n - 1 - (n : ℝ) • (M - 1) + (M ^ n - 1) * (M - 1) := by
        rw [pow_succ, add_smul, one_smul, sub_mul, one_mul, mul_sub, mul_one]
        abel
      rw [he]
      apply (norm_add_le _ _).trans
      have hb := (norm_mul_le (M ^ n - 1) (M - 1)).trans (mul_le_mul_of_nonneg_right h₁ hn)
      nlinarith only [h₂, hb, sq_nonneg ‖M - 1‖]

private theorem entry_bound (A : Operator 2) : ‖A 1 0‖ ≤ ‖A‖ := by
  have h := stateVector_mulVec_norm_le A (Ket 0)
  rw [(normalized_iff_stateVector_norm _).mp (normalized_ket 0), mul_one] at h
  have he := (PiLp.norm_apply_le (stateVector (A *ᵥ Ket 0)) 1).trans h
  simpa [stateVector, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket] using he

private theorem iterated_bound (M D : Operator 2) (r : ℕ) {t C : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hrt : (r : ℝ) * t = 1)
    (hc : 0 ≤ C) (hsmall : 4 * (C + ‖D‖) * t ≤ 1)
    (he : ‖M - 1 - t ^ 7 • D‖ ≤ C * t ^ 8) :
    ‖M ^ r - 1‖ ≤ 1 / 2 ∧
    ‖M ^ r - 1 - t ^ 6 • D‖ ≤ ((C + ‖D‖) ^ 2 + C) * t ^ 7 := by
  let K := C + ‖D‖
  have hk : 0 ≤ K := add_nonneg hc (norm_nonneg _)
  have hnear : (r : ℝ) * ‖M - 1‖ ≤ K * t ^ 6 := by
    have hn := norm_sub_le (M - 1 - t ^ 7 • D) (-(t ^ 7 • D))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos ht 7)] at hn
    have hp : t ^ 8 ≤ t ^ 7 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
    have h₀ : ‖M - 1‖ ≤ K * t ^ 7 := by
      unfold K
      linarith only [he, hn, mul_le_mul_of_nonneg_left hp hc]
    calc
      _ ≤ r * (K * t ^ 7) := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = (r * t) * (K * t ^ 6) := by ring
      _ = _ := by rw [hrt, one_mul]
  have h₁ : (r : ℝ) * ‖M - 1‖ ≤ 1 / 4 := by
    have hp : t ^ 6 ≤ t := pow_le_of_le_one ht.le ht₁ (by decide)
    have hz := hnear.trans (mul_le_mul_of_nonneg_left hp hk)
    change 4 * K * t ≤ 1 at hsmall
    linarith only [hz, hsmall]
  obtain ⟨h₂, h₃⟩ := power_linearization M r (by linarith only [h₁])
  refine ⟨by linarith only [h₁, h₂], ?_⟩
  have hpow : ‖M ^ r - 1 - (r : ℝ) • (M - 1)‖ ≤ K ^ 2 * t ^ 7 := by
    apply h₃.trans
    apply (pow_le_pow_left₀ (by positivity) hnear 2).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le ht₁ (by decide)) (sq_nonneg _)
  have htail : ‖(r : ℝ) • (M - 1) - t ^ 6 • D‖ ≤ C * t ^ 7 := by
    have hs : (r : ℝ) * t ^ 7 = t ^ 6 := by
      rw [show (r : ℝ) * t ^ 7 = r * t * t ^ 6 by ring, hrt, one_mul]
    rw [← hs, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
    apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r)).trans_eq
    rw [show (r : ℝ) * (C * t ^ 8) = r * t * (C * t ^ 7) by ring, hrt, one_mul]
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hpow htail)

private theorem transition_lower (M D : Operator 2) {t B L : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hb : 0 ≤ B)
    (hsmall : (L + 2 * B) * t < ‖D 1 0‖)
    (he : ‖M - 1 - t ^ 6 • D‖ ≤ L * t ^ 7) :
    2 * (B * t ^ 8) < ‖M 1 0‖ := by
  have h := (entry_bound _).trans he
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne (by decide),
    sub_zero, Matrix.smul_apply] at h
  have hx := (le_abs_self _).trans (abs_norm_sub_norm_le (t ^ 6 • D 1 0) (M 1 0))
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht 6)] at hx
  have hp : t ^ 8 ≤ t ^ 7 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
  linarith only [h, hx, mul_lt_mul_of_pos_right hsmall (pow_pos ht 6),
    mul_le_mul_of_nonneg_left hp hb]

/-- One step of the printed formula at order two for the three fixed summands. -/
def printedStep (N : ℕ) (t : ℝ) : Operator 2 :=
  multiproductOp generators 1 (mCoeff 2 N) (multiproductSteps 2 N) t

/-- The seventh-order transition survives iteration. The error in the
linearized power is bounded by a fixed multiple of `1/r^7`, with leading
coefficient independent of `r`. -/
theorem repeated_expansion {N : ℕ} (h : 4 ≤ N) :
    ∃ (D : Operator 2) (L : ℝ) (n : ℕ), D 1 0 ≠ 0 ∧ 0 ≤ L ∧
      ∀ r : ℕ, n ≤ r →
        let t := 1 / (r : ℝ)
        ‖printedStep N t ^ r - 1‖ ≤ 1 / 2 ∧
        ‖printedStep N t ^ r - 1 - t ^ 6 • D‖ ≤ L * t ^ 7 := by
  let D := (1 / (4 * N ^ 2 : ℝ)) • suzukiSeries (recursiveSuzukiGenerators generators 1) 7
  have hd : D 1 0 ≠ 0 := by
    unfold D
    rw [Matrix.smul_apply]
    exact smul_ne_zero (by positivity : (1 / (4 * N ^ 2 : ℝ)) ≠ 0) seventh_transition
  obtain ⟨C, hc, herr⟩ := (leading_error h).2.1
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (4 * (C + ‖D‖)))
  refine ⟨D, (C + ‖D‖) ^ 2 + C, n, hd, by positivity, fun r hr => ?_⟩
  have hr' := hn.trans_le (Nat.cast_le.mpr hr)
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hr'
  have hr₀ : 0 < (r : ℝ) := zero_lt_one.trans h₁
  intro t
  have ht : 0 < t := one_div_pos.mpr hr₀
  have ht₁ : t ≤ 1 := (one_div_le_one_div_of_le zero_lt_one h₁.le).trans_eq (by norm_num)
  have hrt : (r : ℝ) * t = 1 := by unfold t; field_simp
  have hs : 4 * (C + ‖D‖) * t ≤ 1 := by
    rw [show t = 1 / (r : ℝ) from rfl, ← mul_div_assoc, mul_one, div_le_iff₀ hr₀, one_mul]
    exact h₂.le
  apply iterated_bound _ _ _ ht ht₁ hrt hc hs
  have hh := herr t (by rwa [abs_of_pos ht])
  have hg : generators.sum = 0 := by
    rw [generators, ← List.smul_sum, input_constraints.2.2, smul_zero]
  rw [originalError, hg, smul_zero, NormedSpace.exp_zero, abs_of_pos ht] at hh
  exact hh

/-- For any fixed nonnegative `B`, after sufficiently many segments the
off-diagonal amplitude is strictly greater than `2B/r^8`. The norm bound
on the entire operator also controls the cost of normalizing the output. -/
theorem repeated_transition {N : ℕ} (h : 4 ≤ N) (B : ℝ) (hb : 0 ≤ B) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      let M := printedStep N (1 / (r : ℝ))
      ‖M ^ r - 1‖ ≤ 1 / 2 ∧ 2 * (B / (r : ℝ) ^ 8) < ‖(M ^ r) 1 0‖ := by
  obtain ⟨D, L, n, hd, _, he⟩ := repeated_expansion h
  have hd' : 0 < ‖D 1 0‖ := norm_pos_iff.mpr hd
  obtain ⟨m, hm⟩ := exists_nat_gt ((L + 2 * B) / ‖D 1 0‖)
  refine ⟨max 1 (max n m), fun r hr => ?_⟩
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  obtain ⟨hrn, hrm⟩ := max_le_iff.mp hr₂
  have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr₁
  have hr₀ := zero_lt_one.trans_le h₁
  have ht : 0 < 1 / (r : ℝ) := one_div_pos.mpr hr₀
  have ht₁ : 1 / (r : ℝ) ≤ 1 := by rwa [div_le_iff₀ hr₀, one_mul]
  have hs : (L + 2 * B) * (1 / (r : ℝ)) < ‖D 1 0‖ := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hr₀, mul_comm ‖D 1 0‖]
    exact (div_lt_iff₀ hd').mp (hm.trans_le (Nat.cast_le.mpr hrm))
  obtain ⟨hnear, htail⟩ := he r hrn
  refine ⟨hnear, ?_⟩
  simpa only [div_pow, one_pow, ← mul_div_assoc, mul_one] using
    transition_lower _ D ht ht₁ hb hs htail

end Qatlib.Papers.HamLCUSim12.SeventhOrder
