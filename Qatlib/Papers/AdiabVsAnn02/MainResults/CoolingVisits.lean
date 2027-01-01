/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingReturns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite probability of a visit past an energy barrier

The initial string is uniform. Each subsequent proposal chooses a
fresh uniform site. The cost may oscillate arbitrarily beneath the
maximum of the selected band, including jumps at individual sites.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Real Finset
open scoped Classical
variable {n k v : ℕ} {δ : ℝ} {H : ℕ → ℝ} {l : List Bath}

/-- Count all starting layers strictly below the barrier. -/
def lowerStart (k : ℕ) (z : Bits n) := ∑ j ∈ range k, mark j z

private theorem low_cost (hb : Band n k v δ) :
    avg (fair n) (lowerStart k) ≤ n*exp (-(δ^2)*(n:ℝ)) := by
  simp only [avg,lowerStart,fair_mass,mul_sum]
  rw [sum_comm]
  have hh (j : ℕ) (hj : j ∈ range k) :
      ∑ z : Bits n, (1/2:ℝ)^n*mark j z ≤ exp (-(δ^2)*(n:ℝ)) := by
    rw [← mul_sum]
    exact fair_layer hb (mem_range.mp hj).le
  apply (sum_le_sum hh).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast hb.2.1.trans hb.2.2.1) (exp_pos _).le

private theorem excursion_avg (hn : 0 < n) (ht : Top H k v) (hb : Band n k v δ)
    (hc : Cooled l) :
    avg (fair n) (visit H k v l) ≤ (l.length+1:ℝ)*exp (-(δ^2)*(n:ℝ)) := by
  simp only [avg,fair_mass,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (excursion_mass hn ht hc) (by positivity :
    0 ≤ (1/2:ℝ)^n)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fair_layer hb le_rfl) (by positivity)

/-- The initial and terminal strings count as possible visits. A
width δn and separation δn below the middle give an exponentially
small first-hit probability for polynomially many cooled updates. -/
theorem hit_bound (hn : 0 < n) (ht : Top H k v) (hb : Band n k v δ)
    (hc : Cooled l) {G : Bits n → Prop} (hG : ∀ z, G z → hammingWeight z ≤ k) :
    avg (fair n) (hit (uniformStep H) G l) ≤
      ((n:ℝ)+(l.length+1:ℝ)^2)*exp (-(δ^2)*(n:ℝ)) := by
  let d := (l.length:ℝ)*(l.length+1:ℝ)*exp (-(δ^2)*(n:ℝ))
  have hp (z : Bits n) : hit (uniformStep H) G l z ≤
      lowerStart k z+visit H k v l z+d := by
    rcases lt_or_ge (hammingWeight z) k with h|h
    · have hu : 1 ≤ lowerStart k z := by
        have ht' : mark (hammingWeight z) z = 1 := by simp [mark]
        exact ht'.symm.trans_le (single_le_sum (f := fun j => mark j z)
          (fun j _ => (mark_bounds j z).1) (mem_range.mpr h))
      have hd : 0 ≤ d := by unfold d; positivity
      linarith only [hu,hd,(visit_bounds hn H k v l z).1,(hit_bounds (uniform_bounded hn H) G l z).2]
    · exact (with_returns hn ht hb hc hG z h).trans (add_le_add
        (le_add_of_nonneg_left (sum_nonneg fun j _ => (mark_bounds j z).1)) le_rfl)
  apply (avg_mono (fair_bounds n) hp).trans
  rw [avg_add]
  have hh : avg (fair n) (fun z => lowerStart k z+visit H k v l z) =
      avg (fair n) (lowerStart k)+avg (fair n) (visit H k v l) := by
    simp [avg,mul_add,sum_add_distrib]
  rw [hh]
  unfold d
  linarith only [low_cost hb,excursion_avg hn ht hb hc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
