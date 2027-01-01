/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Inverse
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Input
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two translated probes and their parity identities
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


/-- A translated copy of the fixed nonnegative real seed,
centered at a. -/
def probe (a : ℝ) := translation (-a) (cutoff seed)

/-- Reflection interchanges the two probe centers. -/
theorem probe_reflect (a x : ℝ) : probe (-a) x = probe a (-x) := by
  simp only [probe,translation_eval,neg_neg,cutoff_eval,← neg_add,seed.neg]

/-- Reflection leaves the first homogeneous moment unchanged. -/
theorem first_reflect (d : ℕ) (a : ℝ) : first d (probe (-a)) = first d (probe a) := by
  change (∫ x, (primary d x:ℂ)*probe (-a) x) = ∫ x, (primary d x:ℂ)*probe a x
  rw [← integral_neg_eq_self (fun x => (primary d x:ℂ)*probe a x)]
  simp only [primary_neg,probe_reflect]

/-- Reflection reverses the second homogeneous moment. -/
theorem second_reflect (d : ℕ) (a : ℝ) : second d (probe (-a)) = -second d (probe a) := by
  change (∫ x, (secondary d x:ℂ)*probe (-a) x) = -(∫ x, (secondary d x:ℂ)*probe a x)
  rw [← integral_neg_eq_self (fun x => (secondary d x:ℂ)*probe a x)]
  simp only [secondary_neg,Complex.ofReal_neg,neg_mul,integral_neg,neg_neg,probe_reflect]

/-- On the translated probe, take the shift in the observable
instead. The integral is real because the seed is real. -/
theorem probe_integral (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    mass (times f hf (probe a)) = Complex.ofReal (∫ x, f (x+a)*seed x) := by
  change (∫ x, (f x:ℂ)*probe a x) = _
  rw [← integral_add_right_eq_self (fun x => (f x:ℂ)*probe a x) a,← integral_complex_ofReal]
  simp only [probe,translation_eval,add_neg_cancel_right,cutoff_eval,Complex.ofReal_mul]

/-- A probe centered beyond two sees the positive half-line,
at positions bounded below by half the center. -/
theorem seed_location {a : ℝ} (ha : 2 ≤ a) {x : ℝ} (hx : seed x ≠ 0) :
    1 ≤ x+a ∧ a/2 ≤ x+a := by
  have ht : dist x 0 < seed.rOut := lt_of_not_ge fun h => hx (seed.zero_of_le_dist h)
  rw [Real.dist_eq,sub_zero,abs_lt] at ht
  have hr : seed.rOut ≤ 1 := by norm_num [seed]
  constructor <;> linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
