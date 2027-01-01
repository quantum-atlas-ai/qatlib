/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Experiment

@[expose] public section

/-!
# Independent trials and first accepted readout

A tensor product implements independent executions in
[HoyerMoscaDeWolf2003, p. 7]. We keep the earliest accepted index and
discard the rest classically. A false positive is charged to a trial
where it actually occurred.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

open Finset

/-- An accepted output in a specified set of addresses. An empty reply
never belongs to this event, even for the universal set. -/
def returned (b : I → Bool) : Option I → Bool
  | none => false
  | some i => b i

/-- The earlier positive answer takes precedence. -/
def keepFirst : Option I → Option I → Option I
  | none, y => y
  | some i, _ => some i

namespace Experiment

/-- The joint probability of events on two fresh executions is the product
of their probabilities, directly from tensor-product amplitudes. -/
theorem independent (P : Experiment V Y) (Q : Experiment V Z) (x : X)
    (g : Y → Bool) (h : Z → Bool) :
    (P.pair Q).prob x (fun z => g z.1 && h z.2) = P.prob x g * Q.prob x h := by
  unfold prob mass
  change (∑ z : P.Record × Q.Record, if g (P.read z.1) && h (Q.read z.2)
    then ‖(P.pair Q).state x z‖ ^ 2 else 0) = _
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have ht : (P.pair Q).state x (r,s) = P.state x r * Q.state x s := by
    simp only [state, pair, tensorGate_apply]
  rw [ht, norm_mul, mul_pow]
  cases hg : g (P.read r) <;> cases hh : h (Q.read s) <;> simp [hg, hh]

/-- Total probability of every possible readout. -/
theorem total (P : Experiment V Y) (x : X) : P.prob x (fun _ => true) = 1 := by
  simpa [prob, mass, Normalized] using P.normalized x

variable (P Q : Experiment V (Option I))

/-- Probability of returning no answer. -/
def miss (x : X) : ℝ := P.prob x Option.isNone

/-- Probability of accepting an unmarked address. -/
def wrong (x : X) (f : I → Bool) : ℝ := P.prob x (returned fun i => !(f i))

/-- Combine independent executions with left-to-right priority. -/
def append : Experiment V (Option I) := (P.pair Q).map fun z => keepFirst z.1 z.2

/-- Both executions are budgeted, even if the second output is unnecessary. -/
theorem append_calls : (P.append Q).calls = P.calls + Q.calls := rfl

/-- Failing to return an answer means that both trials returned none. -/
theorem append_miss (x : X) : (P.append Q).miss x = P.miss x * Q.miss x := by
  unfold append miss
  rw [map_prob, ← independent]
  congr 1
  funext z
  cases z.1 <;> rfl

/-- The left trial must miss for the second trial to contribute.
This identity accounts for every accepted event exactly. -/
theorem append_returned (x : X) (b : I → Bool) :
    (P.append Q).prob x (returned b) = P.prob x (returned b) +
      P.miss x * Q.prob x (returned b) := by
  rw [append, map_prob, ← mul_one (P.prob x (returned b)), ← Q.total x, miss,
    ← independent, ← independent]
  unfold prob mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  cases hz : ((P.pair Q).read r).1 <;> simp [hz, keepFirst, returned]

/-- Every incorrect first answer is an incorrect answer in some trial. -/
theorem append_wrong (x : X) (f : I → Bool) :
    (P.append Q).wrong x f ≤ P.wrong x f + Q.wrong x f := by
  unfold wrong
  rw [append_returned]
  exact add_le_add le_rfl (mul_le_of_le_one_left (Q.nonneg _ _) (P.le_one _ _))

/-- The first response is either empty, correct, or incorrect. -/
theorem partition (x : X) (f : I → Bool) :
    P.miss x + P.wrong x f + P.prob x (returned f) = 1 := by
  unfold miss wrong prob mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine Eq.trans ?_ (P.normalized x)
  refine sum_congr rfl fun r _ => ?_
  cases hr : P.read r with
  | none => simp [hr, returned]
  | some i => cases hf : f i <;> simp [hr, hf, returned]

end Experiment

end Qatlib.Papers.BndErrSearch03.MainResults.Search
