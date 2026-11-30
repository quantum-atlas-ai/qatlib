/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Qatlib.Papers.HamLCUSim12.Multiproduct.MultiproductCoeffClosedFormHami

/-!
# Stirling factors in the multiproduct coefficient bound

[ChildsWiebe2012], Lemmas 5 and 8, bound the contributions of the
interpolation coefficients. Combining the exact coefficient identity
with the sharp leading Stirling factor preserves both square-root
factors and the exact terminal-node separation. At the endpoint the
zero factorial contributes exactly one. The same bound folds a
factorial in an operator Taylor remainder into a power.

See [the preprint](https://arxiv.org/abs/1202.5822).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.Multiproduct

open Qatlib.Papers.HamLCUSim12.Multiproduct

/-- The sharp leading Stirling factor, with the exact zero factorial
used for the endpoint. -/
def stirlingLower (n : ℕ) : ℝ :=
  if n = 0 then 1 else Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n

/-- The endpoint convention makes the Stirling factor positive even at zero. -/
theorem stirling_lower_pos (n : ℕ) : 0 < stirlingLower n := by
  unfold stirlingLower
  split
  · norm_num
  · rename_i hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity

/-- Mathlib's sharp Stirling lower bound and the exact zero factorial. -/
theorem stirling_lower_le_factorial (n : ℕ) : stirlingLower n ≤ (n.factorial : ℝ) := by
  by_cases hn : n = 0
  · simp [stirlingLower, hn]
  simpa [stirlingLower, hn] using Stirling.le_factorial_stirling n

/-- Folding one factorial in a Taylor remainder keeps the sharp
square-root factor in the denominator. -/
theorem pow_div_factorial_le_stirling {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n / (n.factorial : ℝ) ≤
      (x * Real.exp 1 / (n : ℝ)) ^ n / Real.sqrt (2 * Real.pi * n) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ x ^ n / stirlingLower n :=
      div_le_div_of_nonneg_left (pow_nonneg hx _) (stirling_lower_pos n) (stirling_lower_le_factorial n)
    _ = _ := by
      have hs : Real.sqrt (2 * Real.pi * (n : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hfold : stirlingLower n =
          Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
        simp [stirlingLower, hn.ne']
      rw [hfold, div_pow, div_pow, mul_pow]
      field_simp [hpos.ne', (Real.exp_pos 1).ne', hs]

/-- The exact first-node coefficient is bounded by the product of the
two sharp Stirling factors. The terminal-node gap is kept exactly,
including at the last short node where the second factorial is zero. -/
theorem abs_multiproduct_coeff_le_stirling (k : ℕ) (hk : 1 ≤ k) (N : ℝ)
    (hN : (k : ℝ) < N) (q : Fin (k + 1)) (hq : q.val < k) :
    |mCoeff k N q| ≤
      (2 * (q.val + 1 : ℝ) ^ (2 * (k + 1))) /
        ((N ^ 2 - (q.val + 1 : ℝ) ^ 2) *
          (stirlingLower (k + q.val + 1) * stirlingLower (k - q.val - 1))) := by
  let p : ℝ := q.val + 1
  let d := N ^ 2 - p ^ 2
  let n := k + q.val + 1
  let m := k - q.val - 1
  have hpos : 0 < p := by dsimp [p]; positivity
  have hpK : p ≤ (k : ℝ) := by dsimp [p]; exact_mod_cast (show q.val + 1 ≤ k by omega)
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.cast_nonneg _) hN
  have hd : 0 < d := sub_pos.mpr ((sq_lt_sq₀ hpos.le hNpos.le).mpr (hpK.trans_lt hN))
  have hnodes : NodesDistinct k N := by
    intro j hj
    have hjK : (j.val + 1 : ℝ) ≤ k := by exact_mod_cast (show j.val + 1 ≤ k by omega)
    linarith
  have hcoef := congrArg abs (multiproductCoeffClosedForm k hk N hNpos hnodes q hq)
  have hgap : |p ^ 2 - N ^ 2| = d := by
    rw [abs_of_neg (by dsimp [d] at hd; linarith)]
    dsimp [d]
    ring
  have heq : |mCoeff k N q| * d * ((n.factorial : ℝ) * (m.factorial : ℝ)) =
      2 * p ^ (2 * (k + 1)) := by
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow] at hcoef
    change |mCoeff k N q| * |p ^ 2 - N ^ 2| *
      (|(n.factorial : ℝ)| * |(m.factorial : ℝ)|) =
      1 * |(2 : ℝ)| * |p| ^ (2 * (k + 1)) at hcoef
    rw [hgap, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (m.factorial : ℝ)), abs_of_pos hpos] at hcoef
    norm_num at hcoef ⊢
    exact hcoef
  have hst : stirlingLower n * stirlingLower m ≤ (n.factorial : ℝ) * (m.factorial : ℝ) :=
    mul_le_mul (stirling_lower_le_factorial n) (stirling_lower_le_factorial m)
      (stirling_lower_pos m).le (by positivity)
  change _ ≤ 2 * p ^ (2 * (k + 1)) / (d * (stirlingLower n * stirlingLower m))
  apply (le_div_iff₀ (mul_pos hd (mul_pos (stirling_lower_pos n) (stirling_lower_pos m)))).mpr
  calc
    _ ≤ |mCoeff k N q| * (d * ((n.factorial : ℝ) * (m.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst hd.le) (abs_nonneg _)
    _ = _ := by rw [← mul_assoc, heq]

end Qatlib.Papers.HamLCUSim12.Multiproduct
