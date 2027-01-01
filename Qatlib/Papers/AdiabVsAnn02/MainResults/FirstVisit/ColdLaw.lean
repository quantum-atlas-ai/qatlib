/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Checkpoint
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The equilibrium law at an arbitrary checkpoint below temperature one

For a cold bath, only the already optimal string can have a large
probability in the on branch. The first-visit calculation assigns that
string zero additional probability. This also handles the frozen bath.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- The finite Gibbs law at a unit uphill rate x. The convention
at x = 0 puts the entire mass on the unique optimum. -/
def gibbs (x : ℝ) (z : State n) := weight x z / ∑ y : State n, weight x y

/-- The partition sum is positive even at the zero-temperature endpoint. -/
theorem partition_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 < ∑ z : State n, weight x z := by
  rw [partition]
  positivity

/-- The selected law is normalized. -/
theorem gibbs_total {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ z : State n, gibbs x z = 1 := by
  unfold gibbs
  rw [← sum_div]
  exact div_self (partition_pos hx n).ne'

/-- At a finite inverse temperature the expression is the ordinary
Boltzmann law of the full finite cost including the unit correction. -/
theorem gibbs_eq (β : ℝ) (z : State n) :
    gibbs (Real.exp (-β)) z =
      Real.exp (-β * energy z) / ∑ y : State n, Real.exp (-β * energy y) := by
  simp only [gibbs,weight_eq]

/-- The frozen law selects the unique target. -/
theorem gibbs_frozen (z : State n) : gibbs 0 z = reward z := by
  rw [gibbs,partition]
  rcases z with ⟨b,z⟩
  cases b
  · simp [weight,reward,goal]
  · have h := weight_le z
    by_cases e : hammingWeight z = n
    · simp [weight,reward,goal,e]
    · simp [weight,reward,goal,e,zero_pow (by omega : n-hammingWeight z ≠ 0)]

/-- Variation distance to the law at the chosen checkpoint rate. -/
def error (x : ℝ) (p : State n → ℝ) := (∑ z, |p z - gibbs x z|) / 2

/-- At unit temperature the error is exactly the earlier distance. -/
theorem error_unit (p : State n → ℝ) : error (Real.exp (-1)) p = distance p := rfl

/-- Cost of the checkpoint approximation for any bounded payoff. -/
theorem perturb_value {x : ℝ} {p f : State n → ℝ} (hx : 0 ≤ x)
    (hp : ∑ z, p z = 1) (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) :
    value p f ≤ value (gibbs x) f + error x p := by
  have h (z : State n) :
      2 * (p z * f z - gibbs x z * f z) ≤ |p z - gibbs x z| + (p z - gibbs x z) := by
    rcases le_total 0 (p z - gibbs x z) with h|h
    · rw [abs_of_nonneg h]
      linarith [mul_le_of_le_one_right h (hf z).2]
    · rw [abs_of_nonpos h]
      linarith [mul_nonpos_of_nonpos_of_nonneg h (hf z).1]
  have he := sum_le_sum (s := univ) fun z _ => h z
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,hp,gibbs_total hx] at he
  unfold value error
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
