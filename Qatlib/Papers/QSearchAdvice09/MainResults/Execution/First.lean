/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Feasible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No cost-free certificate for a unique mark in a nontrivial list

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

variable {O V : Operator d} {P : VariableKrausCircuit d}

/-- Selecting one output label can use at most the branch mass. -/
theorem correct_le (ho : O ∈ unitaryGroup (Fin d) ℂ) (hp : variableKrausWellFormed P)
    (A : Operator d) (r : Reader n) (x : Fin n) :
    correct O P A r x ≤ mass A := by
  induction P generalizing A r with
  | halt b =>
    by_cases h : r b [] = x
    · simp [correct,variableKrausEventMass,variableKrausMixedTraces,mixedMass,h,mass]
    · simpa [correct,variableKrausEventMass,variableKrausMixedTraces,h] using! (positive A)
  | step c P ih =>
    cases c with
    | gate G =>
      have hh := (ih hp.2 (G*A) r).trans_eq (gate hp.1 A)
      simpa only [correct,variableKrausEventMass,variableKrausMixedTraces,branch,
        List.map_map,Function.comp_def,mixedMass] using! hh
    | query =>
      have hh := (ih hp (O*A) r).trans_eq (gate ho A)
      simpa only [correct,variableKrausEventMass,variableKrausMixedTraces,branch,
        List.map_map,Function.comp_def,mixedMass] using! hh
  | instrument s K next ih =>
    rw [← Progress.split hp.1 A]
    simp only [correct,variableKrausEventMass,variableKrausMixedTraces,branch,List.map_flatten,
      List.sum_flatten,List.map_ofFn,List.sum_ofFn,List.map_map,Function.comp_def,mixedMass]
    exact sum_le_sum (fun i _ => ih i (hp.2 i) (K i*A) (record r i))

/-- A unit reward for a hit minus one unit per query. -/
theorem count_and_hit (A : Operator d) (r : Reader n) (x : Fin n) :
    reward O P r A x 1 (-1) = correct O P A r x - calls O P A := by
  simp [reward,sub_eq_add_neg]

/-- Until the first call the two oracles are indistinguishable. On a
tree with two distinct desired outputs the deficit between the two
hit probabilities and one initial mass costs at least that much on O. -/
theorem first (ho : O ∈ unitaryGroup (Fin d) ℂ) (hv : V ∈ unitaryGroup (Fin d) ℂ)
    (hp : variableKrausWellFormed P) (A : Operator d) (r : Reader n)
    {x y : Fin n} (h : x ≠ y) :
    reward O P r A x 1 (-1) + reward V P r A y 1 0 ≤ mass A := by
  induction P generalizing A r with
  | halt b =>
    by_cases hx : r b [] = x
    · simp [final_value,hx,h]
    · by_cases hy : r b [] = y
      · simp [final_value,hy,h.symm]
      simpa [final_value,hx,hy] using! (positive A)
  | step c P ih =>
    cases c with
    | gate G =>
      rw [free,free]
      exact (ih hp.2 _ _).trans_eq (gate hp.1 _)
    | query =>
      have hc := nonnegative (P := P) ho hp r (O*A) x
      have ha := (correct_le (P := P) ho hp (O*A) r x).trans_eq (gate ho A)
      have hb := (correct_le (P := P) hv hp (V*A) r y).trans_eq (gate hv A)
      rw [paid (P := P) ho hp,paid (P := P) hv hp]
      simp only [reward] at hc ⊢
      linarith only [ha,hb,hc]
  | instrument s K next ih =>
    rw [observed,observed,← sum_add_distrib,← Progress.split hp.1 A]
    exact sum_le_sum (fun i _ => ih i (hp.2 i) _ _)

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
