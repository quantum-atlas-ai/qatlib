/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Prop34
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized power laws and their exact rank moments

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics

namespace Prior
variable {n : ℕ} {k : ℝ}

theorem total (k : ℝ) (n : ℕ) :
    ∑ i : Fin n, ((i.val : ℝ) + 1) ^ k = powerLawMass k n := by
  rw [powerLawMass_eq_sumPow]
  simpa [sumPow] using! (Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (((i : ℝ) + 1) ^ k)) n)

theorem positive (hn : 1 ≤ n) (k : ℝ) (x : Fin n) : 0 < powerLawProb k n x :=
  div_pos (Real.rpow_pos_of_pos (by positivity) _) (powerLawMass_pos _ _ hn)

theorem law (hn : 1 ≤ n) (k : ℝ) : IsProbDist n (powerLawProb k n) := by
  refine ⟨fun x => (positive hn k x).le,?_⟩
  unfold powerLawProb
  rw [← sum_div,total,div_self (powerLawMass_pos _ _ hn).ne']

theorem ordered (hn : 1 ≤ n) (hk : k < 0) : Antitone (powerLawProb k n) := by
  intro i j h
  apply div_le_div_of_nonneg_right _ (powerLawMass_pos k n hn).le
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (Fin.le_def.mp h)) _) hk.le

/-- All rank moments of the normalized prior, including the constant one. -/
theorem moment (k a : ℝ) (n : ℕ) :
    ∑ i : Fin n, powerLawProb k n i * (((i.val : ℝ)+1)^a) =
    powerLawMass (k+a) n / powerLawMass k n := by
  rw [← total (k+a),sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold powerLawProb
  rw [Real.rpow_add (by positivity),div_mul_eq_mul_div]

theorem classical (k : ℝ) (n : ℕ) :
    classicalAverageQueries (powerLawProb k n) = powerLawD k n := by
  simpa only [Real.rpow_one] using! moment k 1 n

theorem quantum (k : ℝ) (n : ℕ) :
    adviceSqrtSum (powerLawProb k n) = powerLawQ k n := by
  simp only [adviceSqrtSum,Real.sqrt_eq_rpow]
  exact moment k (1 / 2) n

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
