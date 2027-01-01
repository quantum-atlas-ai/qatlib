/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Finite Born events for verifier records

We measure predicates on all computational records, as in
[HoyerMoscaDeWolf2003, Section 2]. A flag can depend on workspace
bits retained by reversible computations.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Qatlib.Foundations.PureStateMath Finset

variable {R : Type} [Fintype R]

/-- The Born mass of an event determined by a Boolean readout of the full record. -/
def mass (v : QState R) (f : R → Bool) : ℝ := ∑ r, if f r then ‖v r‖ ^ 2 else 0

/-- Event mass is exactly the measurement probability of its accepting basis set. -/
theorem mass_measure (v : QState R) (f : R → Bool) :
    mass v f = MeasureProb v (univ.filter fun y => f y) := by
  simp only [MeasureProb, sum_filter, BornProb, mass]

/-- Every Born event has nonnegative mass. -/
theorem mass_nonneg (v : QState R) (f : R → Bool) : 0 ≤ mass v f :=
  sum_nonneg fun _ _ => by split <;> positivity

/-- A normalized state gives each event mass at most one. -/
theorem mass_le_one {v : QState R} (h : Normalized v) (f : R → Bool) : mass v f ≤ 1 :=
  (sum_le_sum (s := univ) (fun r _ =>
    show (if f r then ‖v r‖ ^ 2 else 0) ≤ ‖v r‖ ^ 2 by split <;> simp)).trans_eq h

/-- Enlarging an event can only increase its mass. -/
theorem mass_mono (v : QState R) {f g : R → Bool} (h : ∀ r, f r → g r) :
    mass v f ≤ mass v g := by
  refine sum_le_sum fun r _ => ?_
  by_cases hr : f r
  · simp [hr, h r hr]
  simp only [ite_eq_right hr]
  split <;> positivity

/-- Complementary readouts exhaust the probability. -/
theorem mass_not {v : QState R} (h : Normalized v) (f : R → Bool) :
    mass v (fun x => !(f x)) = 1 - mass v f := by
  apply eq_sub_iff_add_eq.mpr
  unfold mass
  rw [← sum_add_distrib]
  refine Eq.trans ?_ h
  refine sum_congr rfl fun r _ => ?_
  cases h : f r <;> simp [h]

/-- Partition an event by the truth value of an additional predicate. -/
theorem mass_split (v : QState R) (f g : R → Bool) :
    mass v (fun x => f x && g x) + mass v (fun x => !f x && g x) = mass v g := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  cases h : f r <;> simp [h]

/-- The mass of a Boolean union is bounded by the sum of its marginal masses. -/
theorem mass_or (v : QState R) (f g : R → Bool) :
    mass v (fun x => f x || g x) ≤ mass v f + mass v g := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  cases h : f r <;> cases j : g r <;> simp [h,j]

end Qatlib.Papers.BndErrSearch03.MainResults.Search
