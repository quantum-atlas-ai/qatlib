/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp support condition for the classical sample mean

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Filter Finset
open scoped Topology

namespace Sampling
variable {n : ℕ} {p : Fin n → ℝ}

/-- Expected samples up to the cutoff, first averaging over the target. -/
def mean (p : Fin n → ℝ) (t : ℕ) := ∑ x, p x * spent p x t

def support (p : Fin n → ℝ) := univ.filter fun i => 0 < p i

theorem one_contribution (hp : IsProbDist n p) (x : Fin n) :
    HasSum (fun j => p x * active p x j) (if 0 < p x then (1:ℝ) else 0) := by
  rcases (hp.1 x).eq_or_lt with h|h
  · simp [← h]
  · rw [ite_eq_left h]
    simpa [h.ne'] using (geometric hp h).mul_left (p x)

/-- Averaging finite cutoffs avoids a 0 times infinity convention.
The limiting mean is the number of labels with positive mass. -/
theorem support_size (hp : IsProbDist n p) :
    Tendsto (mean p) atTop (𝓝 ((support p).card:ℝ)) := by
  have h : HasSum (fun j => ∑ x, p x * active p x j)
      (∑ x, if 0 < p x then (1:ℝ) else 0) :=
    hasSum_sum fun x _ => one_contribution hp x
  have he (t : ℕ) : mean p t = ∑ j ∈ range t, ∑ x, p x * active p x j := by
    simp only [mean,payment hp,mul_sum]
    rw [sum_comm]
  rw [funext he]
  simpa [support,← sum_filter] using h.tendsto_sum_nat

/-- Each draw uses exactly one sampler access and one membership test. -/
theorem two_oracles (hp : IsProbDist n p) :
    Tendsto (fun t => mean p t + mean p t) atTop (𝓝 (2 * ((support p).card:ℝ))) := by
  rw [two_mul]
  exact (support_size hp).add (support_size hp)

theorem full (hp : IsProbDist n p) (pos : ∀ x, 0 < p x) :
    Tendsto (mean p) atTop (𝓝 (n:ℝ)) := by
  simpa [support,pos] using support_size hp

theorem iff_full (hp : IsProbDist n p) :
    Tendsto (mean p) atTop (𝓝 (n:ℝ)) ↔ ∀ x, 0 < p x := by
  refine ⟨fun h x => ?_,full hp⟩
  have hc : (support p).card = n := by exact_mod_cast tendsto_nhds_unique (support_size hp) h
  have hs := eq_of_subset_of_card_le (subset_univ (support p))
    (show (univ : Finset (Fin n)).card ≤ (support p).card by simp [hc])
  exact (mem_filter.mp (hs.symm ▸ mem_univ x : x ∈ support p)).2

/-- On two labels, mass concentrated on the first gives mean one, while
on the other target the procedure fails at every cutoff. -/
theorem two_labels :
    ∃ p : Fin 2 → ℝ, IsProbDist 2 p ∧
      Tendsto (mean p) atTop (𝓝 1) ∧ ¬Tendsto (mean p) atTop (𝓝 2) ∧
      ∀ t, active p 1 t = 1 ∧ spent p 1 t = t := by
  let p : Fin 2 → ℝ := fun i => if i=0 then 1 else 0
  have hp : IsProbDist 2 p := by
    refine ⟨fun i => by unfold p;split <;> norm_num,by simp [p]⟩
  have hs : support p = {0} := by
    ext i
    by_cases h : i=0 <;> simp [support,p,h]
  have h : Tendsto (mean p) atTop (𝓝 1) := by simpa [hs] using support_size hp
  refine ⟨p,hp,h,fun hu => ?_,impossible hp (by simp [p])⟩
  exact (by norm_num : (1:ℝ) ≠ 2) (tendsto_nhds_unique h hu)

end Sampling

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
