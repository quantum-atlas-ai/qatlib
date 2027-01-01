/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricPath
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Vanishing polynomial-time success in the three-bit example

The event is a visit to an actual minimum of Eq. (13). The finite-step
bound applies regardless of how slowly or rapidly the bath is changed.
Each site proposal is independent and uniform as in the argument on p. 8
of arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing

open Filter Finset
open scoped Topology Classical

variable {n q : ℕ}

/-- A positive Hamming weight incurs a strictly positive cost in the
three-site instance, including at the rightmost two weights. -/
theorem cost_positive (hn : 3 ≤ n) (hq : 3 ≤ q) {w : ℕ} (hw : 0 < w) (hwn : w ≤ n) :
    0 < cost13 q n w := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast Nat.succ_le_of_lt hw
  have h1 : 0 < (n:ℝ)-1 := by linarith
  have h2 : 0 < (n:ℝ)-2 := by linarith
  have he : cost13 q n w =
      (w:ℝ) * ((n:ℝ)-1) * ((n:ℝ)-2) / 6 +
      w * ((n:ℝ)-w) * ((3*(q:ℝ)-1)/6 * ((n:ℝ)-w-1) + ((w:ℝ)-1)/6) := by
    unfold cost13
    ring
  rw [he]
  apply add_pos_of_pos_of_nonneg (by positivity)
  rcases hwn.eq_or_lt with h|h
  · simp [h]
  · have h' : (w:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
    have ha : 0 ≤ (n:ℝ)-w := by linarith
    have hb : 0 ≤ (n:ℝ)-w-1 := by linarith
    have hc : 0 ≤ 3*(q:ℝ)-1 := by linarith
    have hd : 0 ≤ (w:ℝ)-1 := by linarith
    positivity

/-- Zero cost is the minimum because the all-zero input attains it. -/
def solved (q : ℕ) (z : Bits n) : Prop := cost13 q n (hammingWeight z) = 0

/-- Zero cost characterizes precisely the minimizing strings. -/
theorem solved_iff (hn : 3 ≤ n) (hq : 3 ≤ q) (z : Bits n) :
    solved q z ↔ ∀ y : Bits n, cost13 q n (hammingWeight z) ≤ cost13 q n (hammingWeight y) := by
  have ge (y : Bits n) (h : cost13 q n (hammingWeight y) ≤ 0) : solved q y := by
    rcases Nat.eq_zero_or_pos (hammingWeight y) with e|e
    · exact (congrArg (cost13 q n) e).trans (cost13_zero q n)
    · exact False.elim ((not_lt_of_ge h) (cost_positive hn hq e (weight_le y)))
  constructor
  · intro h y
    rw [show cost13 q n (hammingWeight z) = 0 from h]
    exact le_of_not_gt fun hlt => hlt.ne (ge y hlt.le)
  · intro h
    apply ge
    simpa [hammingWeight,bitToNat,cost13_zero] using h (fun _ => false)

private theorem uniform_mono (H : ℕ → ℝ) (b : Bath) {f g : Bits n → ℝ}
    (h : ∀ z, f z ≤ g z) (z : Bits n) : uniformStep H b f z ≤ uniformStep H b g z := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  have ha := b.bounds (H (hammingWeight (flip i z)) - H (hammingWeight z))
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) ha.1)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr ha.2))

private theorem visit_implication (hn : 3 ≤ n) (hq : 3 ≤ q) (l : List Bath) (z : Bits n) :
    hit (uniformStep (cost13 q n)) (solved q) l z ≤
      hit (uniformStep (cost13 q n)) low l z := by
  induction l generalizing z with
  | nil =>
    by_cases hz : low z
    · simpa only [hit,ite_eq_left hz] using
        (hit_bounds (uniform_bounded (show 0 < n by omega) (cost13 q n)) (solved q) [] z).2
    · have ht : ¬solved q z := (cost_positive hn hq
        (show 0 < hammingWeight z by unfold low at hz; omega) (weight_le z)).ne'
      rw [hit,hit,ite_eq_right hz,ite_eq_right ht]
  | cons b l ih =>
    by_cases hz : low z
    · conv_rhs => rw [hit,ite_eq_left hz]
      exact (hit_bounds (uniform_bounded (show 0 < n by omega) _) _ _ _).2
    · have ht : ¬solved q z := (cost_positive hn hq
        (show 0 < hammingWeight z by unfold low at hz; omega) (weight_le z)).ne'
      simp only [hit,ite_eq_right hz,ite_eq_right ht]
      exact uniform_mono _ b ih z

/-- An explicit probability bound for finding a minimizing bit string
at any time up to the end of a prescribed temperature schedule. -/
theorem success_bound (hn : 3 ≤ n) (hq : 3 ≤ q) (l : List Bath) :
    avg (fair n) (hit (uniformStep (cost13 q n)) (solved q) l) ≤
      (255/256:ℝ)^n + l.length * (2 * (999/1000:ℝ)^n) :=
  (avg_mono (fair_bounds n) (visit_implication hn hq l)).trans
    (symmetric_hit (by omega) hq l)

/-- Under any polynomial budget for the number of proposals, the
probability of a first visit to the true minimum tends to zero. -/
theorem polynomial_failure (hq : 3 ≤ q) (l : ℕ → List Bath) (a k : ℕ)
    (hl : ∀ n, (l n).length ≤ a * n^k) :
    Tendsto (fun n => avg (fair n) (hit (uniformStep (cost13 q n)) (solved q) (l n)))
      atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => (255/256:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one k (r := (999/1000:ℝ))
    (by norm_num) (by norm_num)
  have hh := h₁.add (h₂.const_mul (2*a:ℝ))
  rw [mul_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact sum_nonneg fun z _ => mul_nonneg (law_nonneg (fair_bounds n) z)
      (hit_bounds (uniform_bounded (show 0 < n by omega) _) _ _ z).1
  · filter_upwards [eventually_ge_atTop 3] with n hn
    refine (success_bound hn hq (l n)).trans ?_
    have ht : ((l n).length : ℝ) ≤ a * (n:ℝ)^k := by exact_mod_cast hl n
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ 2 * (999/1000:ℝ)^n)).trans_eq (by ring))

/-- Achieving even one-half success requires exponentially many
individual update proposals once n is sufficiently large. -/
theorem exponential_time (hq : 3 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ l : List Bath,
      1/2 ≤ avg (fair n) (hit (uniformStep (cost13 q n)) (solved q) l) →
      1/8 * (1000/999:ℝ)^n ≤ l.length := by
  have h : Tendsto (fun n : ℕ => (255/256:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 3, h.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn hsmall
  intro l hl
  change (255/256:ℝ)^n < 1/4 at hsmall
  rw [show (1000/999:ℝ) = (999/1000:ℝ)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (999/1000:ℝ)^n)).mpr
  linarith [success_bound hn hq l]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing
