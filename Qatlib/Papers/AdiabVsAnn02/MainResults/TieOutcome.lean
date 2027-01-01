/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Returning and visiting a genuine optimizer

The terminal and first-visit events are kept separate. The former
already converges to probability one, so the latter does too.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Finset Barrier Filter
open scoped Classical Topology
variable {n : ℕ}

/-- Indicator of the actual optimizing strings. -/
def win (z : Bits n) : ℝ := if Optimal (cost n) z then 1 else 0

private theorem win_payoff (n : ℕ) : Payoff (win (n := n)) := by
  intro z
  unfold win
  split <;> simp

private theorem all_ones (hn : 0 < n) : energy (fun _ : Fin n => true) = 0 := by
  have hw : hammingWeight (fun _ : Fin n => true) = n := by simp [hammingWeight,bitToNat]
  rw [energy,hw]
  exact (optimum hn le_rfl).mpr rfl

/-- The true optimum is attained precisely by the all-one string. -/
theorem unique (hn : 0 < n) (z : Bits n) :
    Optimal (cost n) z ↔ z = (fun _ => true) := by
  constructor
  · intro h
    have hu : energy z ≤ energy (fun _ => true) := h _
    rw [all_ones hn] at hu
    have hw := (optimum hn (weight_le z)).mp (hu.antisymm (energy_nonneg hn z))
    have he : (hammingWeight (reverseBits z):ℝ) = 0 := by rw [reverse_weight,hw,sub_self]
    have hz : hammingWeight (reverseBits z) = 0 := by exact_mod_cast he
    funext i
    have hi : bitToNat (reverseBits z i) ≤ hammingWeight (reverseBits z) :=
      single_le_sum (f := fun j => bitToNat (reverseBits z j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hz] at hi
    cases h : z i <;> simp [reverseBits,h,bitToNat] at hi ⊢
  · rintro rfl y
    exact (all_ones hn).le.trans (energy_nonneg hn y)

/-- The probability of returning an actual minimizing string at the
last step tends to one. -/
theorem terminal :
    Tendsto (fun n => actual n (n^5) win) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).add
    (tendsto_pow_const_mul_const_pow_of_lt_one 5 (r := (255/256:ℝ))
      (by norm_num) (by norm_num))
  rw [add_zero] at h
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [eventually_ge_atTop 4,h.eventually (gt_mem_nhds hε)] with n hn he
  have hh := terminal_bound hn (win_payoff n)
  have hu : win (fun _ : Fin n => true) = 1 := by
    exact ite_eq_left ((unique (by omega) _).mpr rfl)
  rw [hu] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt he

private theorem bounded (hn : 0 < n) (l : List Bath) :
    Payoff (l.foldr (uniformStep (cost n)) (win (n := n))) := by
  induction l with
  | nil => exact win_payoff n
  | cons b l ih => exact uniform_bounded hn _ _ _ ih

private theorem terminal_le_hits (hn : 0 < n) (l : List Bath) (z : Bits n) :
    l.foldr (uniformStep (cost n)) win z ≤ hit (uniformStep (cost n)) (Optimal (cost n)) l z := by
  induction l generalizing z with
  | nil => simp [hit,win]
  | cons b l ih =>
    rw [hit]
    split
    · exact (bounded hn (b::l) z).2
    · refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
      have ha := b.bounds (energy (flip i z)-energy z)
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) ha.1)
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr ha.2))

/-- In the first-visit formulation used for the general lower bound,
this polynomial schedule likewise has success probability tending to one. -/
theorem visits :
    Tendsto (fun n => success cost n (schedule n (n^5))) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' terminal tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact avg_mono (fair_bounds n) (terminal_le_hits hn _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply (avg_mono (fair_bounds n) (g := fun _ => 1)
      (fun z => (hit_bounds (uniform_bounded hn (cost n)) (Optimal (cost n))
        (schedule n (n^5)) z).2)).trans_eq
    simp [avg,law_total]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
