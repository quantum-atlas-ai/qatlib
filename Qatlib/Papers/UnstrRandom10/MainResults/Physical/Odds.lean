/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Entropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two Hamming balls at the entropy scale

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace EndBand

variable {x y z : Bits n} {q r d μ : ℝ}


/-- Odds at a cutoff. -/
def ratio (q : ℝ) := q/(1-q)

/-- Positivity and the numerical bound used to enlarge the set. -/
theorem Cut.ratio (h : Cut q) :
    0 < EndBand.ratio q ∧ EndBand.ratio q ≤ 1 ∧ 1 ≤ 9*EndBand.ratio q := by
  have hp : 0 < 1-q := by linarith [h.2.1]
  have hq : 0 < q := by linarith [h.1]
  unfold EndBand.ratio
  rw [div_le_one hp,← mul_div_assoc,le_div_iff₀ hp]
  refine ⟨by positivity,?_,?_⟩ <;> linarith [h.1,h.2.1]

/-- The tilted generating polynomial equals the entropy expression. -/
theorem odds_formula (hq : 0 < q) (hu : q < 1) :
    1+ratio q = (2:ℝ)^entropy q * (ratio q)^q := by
  have hp : 0 < 1-q := sub_pos.mpr hu
  have hr : 0 < ratio q := div_pos hq hp
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 1+ratio q = (1-q)⁻¹ := by
    unfold ratio
    field_simp
    ring
  rw [h,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hr,
    ← Real.exp_add]
  conv_lhs => rw [← Real.exp_log (inv_pos.mpr hp),Real.log_inv]
  congr 1
  rw [ratio,Real.log_div hq.ne' hp.ne',entropy]
  field_simp
  ring

/-- The common comparison size 2^(0.49 n). -/
def volume (n : ℕ) : ℝ := (2:ℝ) ^ ((49/100:ℝ)*n)

/-- Include all labels of weight at most nq+1 in the adjacency test. -/
def widened (n : ℕ) (q : ℝ) :=
  Finset.univ.filter fun x : Bits n => (weight x:ℝ) ≤ n*q+1

/-- Unnormalized moment at the wider threshold. -/
theorem widened_moment (n : ℕ) (h : Cut q) :
    ((widened n q).card:ℝ)*(ratio q)^(n*q+1) ≤ (1+ratio q)^n := by
  rw [← weight_poly]
  calc
    _ = ∑ _x ∈ widened n q, (ratio q)^(n*q+1) := by simp
    _ ≤ ∑ x ∈ widened n q, (ratio q)^weight x := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h.ratio.1 h.ratio.2.1 (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      pow_nonneg h.ratio.1.le _

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
