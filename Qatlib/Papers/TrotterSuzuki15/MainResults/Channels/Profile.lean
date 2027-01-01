/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Nested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every commutator maximum in one fixed physical system
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}

/-- Values at all admissible active words and all exact
trajectory times for the fixed generator triple. -/
def measuredBrackets (n k : ℕ) : Set ℝ :=
  {d | ∃ (i : Fin 2) (xs : List (Fin 2)), xs.length = k ∧ ∃ s ∈ Icc 0 clock,
    d = ‖embed (nested i xs (path n s))‖}

/-- Equality of the two complete sets of bracket measurements. -/
theorem readings_eq (n k : ℕ) :
    measuredBrackets n k = readings (initial (pos n) (small n)) k := by
  simp only [measuredBrackets,readings,nested_norm]

/-- The peak norm of the fixed generators at depth k. -/
def profile (n k : ℕ) := sSup (measuredBrackets n k)

/-- The same measured profile is available before and after
embedding into the fixed physical space. -/
theorem profile_eq (n : ℕ) : profile n = peak (initial (pos n) (small n)) := by
  funext k
  rw [profile,readings_eq,peak]

/-- All terms used in the numerical series are zero, with
the maxima attained on the actual trajectory. -/
theorem bracket_zero (n : ℕ) (hk : 2 ≤ k) : IsGreatest (measuredBrackets n k) 0 := by
  rw [readings_eq]
  exact attained_zero _ hk

/-- The fixed Lie algebra is noncommutative. The first bracket
has norm one at every time on each chosen input. -/
theorem first_nonzero (n : ℕ) (s : ℝ) :
    ‖embed (nested 1 [0] (path n s))‖ = 1 := by
  rw [nested_norm]
  exact nontrivial _ (initial_norm (pos n) (small n)) s

/-- The count test has a genuinely convergent series with
value zero at every positive order. -/
theorem series_test (n p r : ℕ) (hp : 0 < p) :
    Converges (2*p) (Wall.size p) r clock (profile n) ∧
    Trajectory.budget (2*p) (Wall.size p) r clock (profile n) = 0 := by
  rw [profile_eq]
  exact cost_zero _ _ _ _ hp

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
