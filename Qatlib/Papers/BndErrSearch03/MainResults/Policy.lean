/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.BoundedSearch

@[expose] public section

/-!
# Stopping at the first accepted address

For the unknown-count variant of [HoyerMoscaDeWolf2003, p. 7] a
controller starts the next independent stage exactly on an empty reply.
A finite product circuit implements every truncated output distribution.
Only prefixes actually visited by the controller are charged.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

/-- An input-independent schedule of fresh circuits. The only possible
continuation is to advance by one stage on an empty reply. -/
structure Policy (V : Verifier X I W) where
  /-- The circuit executed at each stage, conditional on reaching it. -/
  run : ℕ → Experiment V (Option I)

namespace Policy

variable (A : Policy V) (x : X)

/-- A neutral experiment with zero cost and no answer. -/
def empty (V : Verifier X I W) : Experiment V (Option I) :=
  ⟨Bool, false, fun _ => 1, fun _ => none, 0, Uses.free _ (Matrix.unitaryGroup _ ℂ).one_mem⟩

/-- Deferred measurement realization of the first s stages, with no queries
made at length zero. -/
def truncate : ℕ → Experiment V (Option I)
  | 0 => empty V
  | s+1 => (truncate s).append (A.run s)

/-- Probability the controller reaches stage s. -/
def reach (s : ℕ) : ℝ := (A.truncate s).miss x

/-- First accepted address lies in b and is obtained at stage s. -/
def hit (b : I → Bool) (s : ℕ) : ℝ :=
  A.reach x s * (A.run s).prob x (returned b)

/-- Probability that the controller stops at stage s. -/
def exits (s : ℕ) : ℝ := A.hit x (fun _ => true) s

/-- Expected cost contribution of stopping at s. Pay for exactly the
calls made in the first s+1 stages, including all final verifications. -/
def payment (s : ℕ) : ℝ := A.exits x s * (A.truncate (s+1)).calls

/-- Unconditional expected query count of the stopped execution. -/
def expected : ℝ := ∑' s, A.payment x s

/-- The prefix circuit pays for every stage included in it. -/
theorem truncate_calls (s : ℕ) : (A.truncate s).calls = ∑ j ∈ range s, (A.run j).calls := by
  induction s with
  | zero => rw [truncate, sum_range_zero]; rfl
  | succ s ih => rw [truncate, Experiment.append_calls, ih, sum_range_succ]

/-- Stage zero is reached with certainty. -/
theorem reach_zero : A.reach x 0 = 1 := by
  rw [reach, truncate]
  exact (empty V).total x

/-- The continuation law is the product of the reach and conditional miss probabilities. -/
theorem reach_succ (s : ℕ) :
    A.reach x (s+1) = A.reach x s * (A.run s).miss x := by
  rw [reach, truncate, Experiment.append_miss, reach]

/-- A reach probability is between zero and one. -/
theorem reach_bounds (s : ℕ) : 0 ≤ A.reach x s ∧ A.reach x s ≤ 1 :=
  ⟨(A.truncate s).nonneg _ Option.isNone, (A.truncate s).le_one _ Option.isNone⟩

/-- Nonnegativity of all first-hit events. -/
theorem hit_nonneg (b : I → Bool) (s : ℕ) : 0 ≤ A.hit x b s :=
  mul_nonneg (A.reach_bounds x s).1 ((A.run s).nonneg _ _)

/-- The law of the first hit up to a cutoff agrees with the actual measured
distribution of the corresponding finite product of circuits. -/
theorem hit_sum (b : I → Bool) (s : ℕ) :
    ∑ j ∈ range s, A.hit x b j = (A.truncate s).prob x (returned b) := by
  induction s with
  | zero =>
    rw [sum_range_zero, truncate]
    simp [Experiment.prob, mass, empty, returned]
  | succ s ih =>
    rw [sum_range_succ, ih, truncate, Experiment.append_returned]
    rfl

/-- A stop at s has probability at most that of reaching s. -/
theorem exits_le (s : ℕ) : A.exits x s ≤ A.reach x s :=
  mul_le_of_le_one_right (A.reach_bounds x s).1 ((A.run s).le_one _ _)

/-- At a finite cutoff there has either been exactly one first hit or
the process still has no answer. -/
theorem exits_sum (s : ℕ) :
    ∑ j ∈ range s, A.exits x j = 1 - A.reach x s := by
  unfold exits
  rw [hit_sum]
  have he : returned (fun _ : I => true) = fun z => !z.isNone := by
    funext z
    cases z <;> rfl
  rw [he, Experiment.complement]
  rfl

/-- Wrong and correct first hits partition the full stop probability. -/
theorem hit_split (b : I → Bool) (s : ℕ) :
    A.hit x b s + A.hit x (fun i => !(b i)) s = A.exits x s := by
  let P := A.run s
  have hp := P.partition x b
  have he : returned (fun _ : I => true) = fun z => !z.isNone := by
    funext z
    cases z <;> rfl
  unfold exits hit
  rw [← mul_add, he, Experiment.complement]
  congr 1
  unfold Experiment.miss Experiment.wrong at hp
  change P.prob x (returned b) + P.prob x (returned fun i => !(b i)) =
    1 - P.prob x Option.isNone
  linarith

/-- The total first-hit mass of any event is well defined even when the
controller may keep running forever on some inputs. -/
theorem hit_summable (b : I → Bool) : Summable (A.hit x b) :=
  summable_of_sum_range_le (c := 1) (A.hit_nonneg x b)
    fun s => (A.hit_sum x b s).le.trans ((A.truncate s).le_one _ _)

end Policy

end Qatlib.Papers.BndErrSearch03.MainResults.Search
