/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Tilt
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Uniformly controlling tails during the very hot steps

The cutoff rate b is chosen after the width and tilt. Choosing b larger
than the exponential base of the tail estimate absorbs the possible
growth of the density along the high-temperature prefix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Pointwise density bound while the bath rate is at least b. -/
def density (b : ℝ) (n : ℕ) := (b⁻¹)^(n+1) * (1/2:ℝ)^(n+1)

/-- Maximum contribution from the two leaf tails of one root branch. -/
def loss (s n : ℕ) (a b : ℝ) := b⁻¹ * (ratio s a / b)^n

/-- The scaled Gibbs law permits a density bound for every cutoff b. -/
theorem cover_density {b x : ℝ} (hb : 0 < b) (hu : b ≤ 1) (hx : b ≤ x) (z : State n) :
    cover x z ≤ density b n := by
  refine (cover_mono hb hx z).trans ?_
  rw [cover,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (start_nonneg z)
  have hl := neg_nonneg.mpr (Real.log_nonpos hb.le hu)
  calc
    _ ≤ Real.exp ((-Real.log b)*((n:ℝ)+1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_self _ (energy_range z).1) hl)
    _ = _ := by
      rw [mul_comm,← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.exp_nat_mul,Real.exp_neg,
        Real.exp_log hb]

/-- Under any dominated branch law, the total tail charge is
exponentially small as soon as b exceeds the tilt base. -/
theorem tail_cost {s : ℕ} {a b : ℝ} (ha : 1 < a)
    {p : Bits n → ℝ} (hp : ∀ z, p z ≤ density b n) :
    (∑ z, p z * tails s a z) ≤ loss s n a b := by
  refine (sum_le_sum (s := univ) (fun z _ =>
    mul_le_mul_of_nonneg_right (hp z) (tails_nonneg s ha z))).trans_eq ?_
  have he := tails_mean n s a
  simp only [avg,fair_mass,← mul_sum] at he
  rw [← mul_sum,density,loss,pow_succ,pow_succ,div_eq_mul_inv,mul_pow]
  calc
    _ = (b⁻¹)^n*b⁻¹*(1/2) * ((1/2:ℝ)^n * ∑ z : Bits n, tails s a z) := by ring
    _ = _ := by rw [he]; ring

/-- Central and exceptional configurations obey a single two-sided
estimate for an off-to-on acceptance probability. -/
theorem activate {s : ℕ} {a : ℝ} (hn : (2*s+2)^2 ≤ n) (ha : 1 < a)
    (d : Bath) (z : Bits n) :
    d.accept (energy (true,z) - energy (false,z)) ∈
      Set.Icc ((d.rate^block s n)^(s+2) - tails s a z)
        ((d.rate^block s n)^s + tails s a z) := by
  by_cases h : central s z
  · obtain ⟨hl,hu⟩ := up_central hn h d
    exact ⟨(sub_le_self _ (tails_nonneg _ ha _)).trans hl,
      hu.trans (le_add_of_nonneg_right (tails_nonneg _ ha _))⟩
  · have hh := covers_band ha h
    have hb := d.rate_bounds
    have he : (d.rate^block s n)^(s+2) ≤ 1 :=
      pow_le_one₀ (pow_nonneg hb.1 _) (pow_le_one₀ hb.1 hb.2)
    exact ⟨(sub_nonpos.mpr (he.trans hh)).trans (d.bounds _).1,
      (d.bounds _).2.trans (le_add_of_nonneg_of_le
        (pow_nonneg (pow_nonneg hb.1 _) _) hh)⟩

/-- A root proposal can leave an on root unchanged only in the
exceptional set. -/
theorem stay {s : ℕ} {a : ℝ} (hn : (2*s+2)^2 ≤ n) (ha : 1 < a)
    (d : Bath) (z : Bits n) :
    1-d.accept (energy (false,z) - energy (true,z)) ≤ tails s a z := by
  by_cases h : central s z
  · rw [down_central hn h,sub_self]
    exact tails_nonneg _ ha _
  · exact (sub_le_self _ (d.bounds _).1).trans (covers_band ha h)

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
