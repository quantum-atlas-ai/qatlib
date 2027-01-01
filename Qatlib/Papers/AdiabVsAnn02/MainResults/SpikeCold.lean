/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeWarm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Crossing the spike in the cold part of a run

For n = 4m, a trajectory starting strictly above the spike can reach
the all-zero solution only by crossing from m+1 to m. Section 5 gives
the energy increment. Here it is charged for every possible first
crossing in the entire remaining schedule.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike

open scoped Classical
variable {m : ℕ}

/-- The exact energy of Eq. (32) on the bit cube. -/
def energy (z : Bits (4*m)) : ℝ := spikeCost (4*m) (hammingWeight z)

/-- A visit to the zero-weight layer. -/
def goal (z : Bits (4*m)) : Prop := hammingWeight z = 0

/-- For positive m this layer is exactly the set of zero-energy strings. -/
theorem goal_iff (hm : 0 < m) (z : Bits (4*m)) : goal z ↔ energy z = 0 := by
  unfold goal energy
  by_cases h : hammingWeight z = m
  · rw [h,spikeCost_four_mul]
    simp [hm.ne']
  · rw [spikeCost_off _ _ (by omega)]
    simp

/-- Per-proposal ceiling after the bath has cooled. -/
def cliff (m : ℕ) := (3/4:ℝ)^(3*m-1)

/-- The cold crossing bound is no larger than twice the hot tail rate. -/
theorem cliff_le (hm : 0 < m) : cliff m ≤ 2 * decay^m := by
  have h : cliff m * (3/4:ℝ) = ((3/4:ℝ)^3)^m := by
    rw [cliff,← pow_succ,show 3*m-1+1=3*m by omega,pow_mul]
  have hd : ((3/4:ℝ)^3)^m ≤ decay^m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num [decay]) _
  have h₀ : 0 ≤ decay^m := pow_nonneg (by norm_num [decay]) _
  linarith

private theorem entry_bound (hm : 0 < m) {b : Bath} (hb : b.rate ≤ 3/4)
    {z y : Bits (4*m)} (hz : hammingWeight z = m+1) (hy : hammingWeight y = m) :
    b.accept (energy y - energy z) ≤ cliff m := by
  have he : 3*(m:ℝ)-1 = ((3*m-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3*m)]
    push_cast
    rfl
  rw [energy,energy,hz,hy,spikeCost_four_mul_gap,he,Bath.up]
  exact pow_le_pow_left₀ b.rate_bounds.1 hb _

/-- From above the barrier the probability of reaching the optimum
during any sequence of cold proposals is at most the sum of the
individual crossing allowances. -/
theorem cold (hm : 0 < m) (l : List (Choice (Fin (4*m))))
    (hl : ∀ c ∈ l, c.bath.rate ≤ 3/4) (z : Bits (4*m)) (hz : m < hammingWeight z) :
    hit (step energy flip) goal l z ≤ l.length * cliff m := by
  induction l generalizing z with
  | nil => simp [hit,goal,show hammingWeight z ≠ 0 by omega]
  | cons c l ih =>
    have hr : ∀ d ∈ l, d.bath.rate ≤ 3/4 := fun d hd => hl _ (List.mem_cons_of_mem _ hd)
    have hg : ¬goal z := by unfold goal; omega
    rw [hit,ite_eq_right hg,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    let y := flip c.site z
    let f := hit (step energy flip) goal l
    have h₀ : 0 ≤ cliff m := by unfold cliff; positivity
    have hs : f z ≤ l.length * cliff m := ih hr z hz
    rcases le_or_gt (hammingWeight y) m with he|he
    · have hw := flip_weight c.site z
      change hammingWeight y + _ = _ at hw
      have ht : hammingWeight y = m ∧ hammingWeight z = m+1 := by
        cases h : z c.site <;> simp [bitToNat,h] at hw <;> omega
      let a := c.bath.accept (energy y - energy z)
      have ha : a ≤ cliff m := entry_bound hm (hl c (List.mem_cons_self ..)) ht.2 ht.1
      have hp : 0 ≤ a := (c.bath.bounds _).1
      have hu := hit_bounds (step_bounded energy flip) goal l
      have h₁ : a*f y ≤ cliff m :=
        (mul_le_of_le_one_right hp (hu y).2).trans ha
      have h₂ : (1-a)*f z ≤ l.length * cliff m :=
        (mul_le_of_le_one_left (hu z).1 (sub_le_self _ hp)).trans hs
      change a*f y + (1-a)*f z ≤ _
      linarith
    · exact (propose_le energy c.bath z y hs (ih hr y he)).trans (le_add_of_nonneg_right h₀)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike
