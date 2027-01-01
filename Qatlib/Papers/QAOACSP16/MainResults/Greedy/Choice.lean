/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Partition
public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Absolute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A correction of the sign choice in (6.9)

A true mask bit indicates a greedy variable. Compare both
possible scores on its active constraints and choose the better
bit, resolving a tie in favor of true. Every other bit retains
its initially sampled value.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P)

/-- The coefficient of the j-th sign in the given table. -/
def gradient (j : V) (x : V → Bool) (i : Fin F.m) (p : P) := slope (F.pred i p) j x

variable (r x : V → Bool)

/-- Sum of all responses in the group of active clauses at j. -/
def response (j : V) (ω : Fin F.m → P) :=
  subtotal (gradient F j x) (active F.scope r j) ω

/-- Greedy simultaneous update maximizing each active group. -/
def output (ω : Fin F.m → P) (j : V) : Bool :=
  if r j then decide (0 ≤ response F r x j ω) else x j

/-- One predicate value minus its sampled table mean. -/
def improvement (i : Fin F.m) (ω : Fin F.m → P) :=
  (F.pred i (ω i)).val (output F r x ω) - constraintMean (F.pred i (ω i))

/-- The improvement of the whole assignment in count units. -/
def score (ω : Fin F.m → P) :=
  satValue (F.instance ω) (output F r x ω) - mu (F.instance ω) * F.m

/-- Summation of centered terms is exactly the full improvement. -/
theorem score_sum (ω : Fin F.m → P) :
    score F r x ω = ∑ i, improvement F r x i ω := by
  change (∑ i, (F.pred i (ω i)).val (output F r x ω)) -
    ((∑ i, constraintMean (F.pred i (ω i))) / F.m) * F.m = _
  rw [div_mul_cancel₀ _ (by exact_mod_cast F.hm.ne')]
  simp only [improvement,Finset.sum_sub_distrib]

/-- An inactive label has no effect on the returned assignment. -/
theorem unaffected (i : Fin F.m) (hi : ∀ j, i ∉ active F.scope r j) :
    uses (Finset.univ.erase i) (output F r x) := by
  intro ω ψ h
  funext j
  have hr : response F r x j ω = response F r x j ψ := by
    unfold response subtotal
    refine Finset.sum_congr rfl fun t ht => congrArg (gradient F j x t) (h t ?_)
    exact Finset.mem_erase.mpr ⟨fun e => hi j (e ▸ ht),Finset.mem_univ _⟩
  rw [output,output,hr]

/-- The chosen sign realizes the absolute response for every group,
including an empty one. -/
theorem realizes (j : V) (ω : Fin F.m → P) :
    sgn (output F r x ω j) * response F r x j ω = |response F r x j ω| := by
  by_cases hj : r j = true
  · by_cases hs : 0 ≤ response F r x j ω
    · simp [output,hj,sgn,hs,abs_of_nonneg]
    · simp [output,hj,sgn,hs,abs_of_neg (lt_of_not_ge hs)]
  · have he : active F.scope r j = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      exact hj (by simpa using active_bit F.scope hi (site F.scope hi))
    simp [response,subtotal,he]

/-- Every site in an active scope except the greedy one stays fixed. -/
theorem slice (j : V) (ω : Fin F.m → P) (i : Fin F.m) (hi : i ∈ active F.scope r j) :
    improvement F r x i ω = offset (F.pred i (ω i)) j x +
      sgn (output F r x ω j) * gradient F j x i (ω i) := by
  apply Greedy.split
  intro t ht htj
  rw [F.pred_scope] at ht
  rw [output,active_bit F.scope hi ht]
  simp [htj]

/-- Pointwise gain in one active group. -/
theorem group (j : V) (ω : Fin F.m → P) :
    (∑ i ∈ active F.scope r j, improvement F r x i ω) =
      (∑ i ∈ active F.scope r j, offset (F.pred i (ω i)) j x) +
        |response F r x j ω| := by
  rw [Finset.sum_congr rfl (slice F r x j ω),Finset.sum_add_distrib,← Finset.mul_sum]
  exact congrArg (_ + ·) (realizes F r x j ω)

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
