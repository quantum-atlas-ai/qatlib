/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversaryKSum12.ArrayWitness.SourceModel

/-!
# Scalar estimates for the orthogonal-array adversary

For the coefficients of [BelovsSpalek2012], §3.5,
the numerator scale is exactly twice the target power of the input length. The two scalar
terms of Lemma 10 have a common bound depending only on the tuple size.
The matrix norm estimates are separate obligations.

[Fixed preprint](https://arxiv.org/abs/1206.6528v2).
-/

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdversaryKSum12.AdversaryBridge

/-- The two competing terms of Lemma 10's bound at index `m`:
`max(α_m m^{(k−1)/2}, (α_m − α_{m+1}) n^{k/2})`.  The second term is the
difference of consecutive coefficients produced by the `S2` blocks under the
`E_m ↦ E_0 ⊗ E_m` mapping of Eq. (6). -/
def lemma10Coeff (n k : ℕ) (α : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (α m * (m : ℝ) ^ (((k : ℝ) - 1) / 2))
    ((α m - α (m + 1)) * (n : ℝ) ^ ((k : ℝ) / 2))

open Qatlib.Papers.AdversaryKSum12.ArrayWitness

/-- The coefficient at zero gives exactly twice the target growth scale in equation (8). -/
theorem alphaOpt_zero_scale (n k : ℕ) (hn : 0 < n) :
    alphaOpt n k 0 * (n : ℝ) ^ ((k : ℝ) / 2) =
      2 * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [alphaOpt, Nat.cast_zero, zero_div, sub_zero]
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, ← Real.rpow_add hn']
  congr 2
  field_simp
  ring

/-- Equation (8) uniformly bounds both terms in Lemma 10 for every positive tuple size.
The constant is independent of the input length and the coefficient index. -/
theorem lemma10Coeff_alphaOpt_le (n k m : ℕ) (hn : 0 < n) (hk : 1 ≤ k) :
    lemma10Coeff n k (alphaOpt n k) m ≤ 2 * (2 : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  let a : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  let b : ℝ := ((k : ℝ) - 1) / 2
  let r : ℝ := (n : ℝ) ^ a
  let s : ℝ := (n : ℝ) ^ (-(a * b))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hr : 0 < r := Real.rpow_pos_of_pos hn' _
  have hs : 0 < s := Real.rpow_pos_of_pos hn' _
  have hcoeff (i : ℕ) : alphaOpt n k i = max (2 - (i : ℝ) / r) 0 * s := by
    unfold alphaOpt
    congr 2
    dsimp [a, b]
    field_simp
    ring
  have hcancel : s * r ^ b = 1 := by
    dsimp [s, r]
    rw [← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
    simp
  have hslope : s * (n : ℝ) ^ ((k : ℝ) / 2) = r := by
    dsimp [s, r]
    rw [← Real.rpow_add hn']
    congr 1
    dsimp [a, b]
    field_simp
    ring
  have hconst : 1 ≤ (2 : ℝ) ^ b := Real.one_le_rpow (by norm_num) hb
  unfold lemma10Coeff
  rw [hcoeff, hcoeff]
  apply max_le
  · change max (2 - (m : ℝ) / r) 0 * s * (m : ℝ) ^ b ≤ 2 * (2 : ℝ) ^ b
    by_cases hm : (m : ℝ) ≤ 2 * r
    · have hclip : max (2 - (m : ℝ) / r) 0 ≤ 2 :=
        max_le (sub_le_self _ (by positivity)) (by norm_num)
      calc
        _ ≤ 2 * s * (2 * r) ^ b := mul_le_mul (mul_le_mul_of_nonneg_right hclip hs.le)
          (Real.rpow_le_rpow (by positivity) hm hb) (by positivity) (by positivity)
        _ = (2 * (2 : ℝ) ^ b) * (s * r ^ b) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
          ring
        _ = _ := by rw [hcancel, mul_one]
    · have hclip : 2 - (m : ℝ) / r ≤ 0 := by
        have := (le_div_iff₀ hr).2 (le_of_not_ge hm)
        linarith
      rw [max_eq_right hclip, zero_mul, zero_mul]
      positivity
  · change (_ - _) * _ ≤ 2 * (2 : ℝ) ^ b
    have hstep : max (2 - (m : ℝ) / r) 0 -
        max (2 - ((m + 1 : ℕ) : ℝ) / r) 0 ≤ 1 / r := by
      push_cast
      rw [sub_le_iff_le_add]
      apply max_le
      · have := le_max_left (2 - ((m : ℝ) + 1) / r) 0
        linarith only [this, add_div (m : ℝ) 1 r]
      · positivity
    rw [← sub_mul, mul_assoc, hslope]
    exact ((le_div_iff₀ hr).1 hstep).trans (by linarith)

end Qatlib.Papers.AdversaryKSum12.AdversaryBridge
