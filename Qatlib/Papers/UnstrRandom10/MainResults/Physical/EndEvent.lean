/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.BallSize
public import Mathlib.Data.Nat.Choose.Cast
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.SmallGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combining the two forbidden configurations with the printed coefficient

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


open scoped Topology

/-- One event precludes adjacent words in the enlarged set or two low
neighbors of a common word, uniformly in the time parameter. -/
def defective (q : ℝ) (π : Equiv.Perm (Bits n)) :=
  centered (widened n q) 2 π ∨ crowded (cheap n q) 2 π

/-- Union bound directly for two events. -/
theorem union_two {Ω : Type} [Fintype Ω] (p q : Ω → Prop) :
    chance (fun x => p x ∨ q x) ≤ chance p + chance q := by
  have h (x : Ω) : flag (p x ∨ q x) ≤ flag (p x) + flag (q x) := by
    by_cases hp : p x <;> by_cases hq : q x <;> simp [flag,hp,hq]
  unfold chance tally
  rw [← add_div,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

/-- The exact numbers of bit sets absorb the extra layer even with the
factor one in the printed total failure bound. -/
theorem fault_bound (h : Cut q) (hn : 162 ≤ n) :
    chance (fun π : Equiv.Perm (Bits n) => defective q π) ≤ (n:ℝ)^2 * decay n := by
  have ha := centered_le (widened n q) (show 0 < 2 by decide)
  rw [show 2-1 = (1:ℕ) from rfl,Nat.choose_one_right] at ha
  have he := ha.trans (two_cost _ (Nat.cast_nonneg _) (added_layer h n))
  have hh := (crowded_le (cheap n q) 2).trans (two_cost _ (Nat.cast_nonneg _)
    (show ((cheap n q).card:ℝ) ≤ 1*volume n by rw [one_mul]; exact size h n))
  refine (union_two _ _).trans ((add_le_add he hh).trans ?_)
  rw [← add_mul,Nat.cast_choose_two]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ decay n by unfold decay; positivity)
  have hn' : (162:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- The printed failure bound vanishes along all natural sizes. -/
theorem decay_limit : Tendsto (fun n : ℕ => (n:ℝ)^2 * decay n) atTop (𝓝 0) := by
  exact tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

/-- The two simultaneous neighborhood controls hold with high probability. -/
theorem fault_rare (h : Cut q) :
    Tendsto (fun n => chance (fun π : Equiv.Perm (Bits n) => defective q π)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => chance_nn _) ?_ decay_limit
  filter_upwards [eventually_ge_atTop 162] with n hn
  exact fault_bound h hn

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
