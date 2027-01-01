/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.BitAccess
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.CountedEvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reports and costs in a concrete decision procedure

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

/-- A physical execution tree and the classical report attached to
each observed history. -/
structure Plan (n d : ℕ) where
  tree : VariableKrausCircuit d
  legal : variableKrausWellFormed tree
  decoder : Reader n

/-- A linear payoff on correctness and total membership calls.
Taking (1,0) and (0,1) recovers the two statistics separately. -/
def reward (O : Operator d) (P : VariableKrausCircuit d) (r : Reader n)
    (A : Operator d) (x : Fin n) (u v : ℝ) :=
  u*correct O P A r x + v*calls O P A

variable {O : Operator d} {P : VariableKrausCircuit d}

/-- A terminal report has no pending query cost. -/
theorem final_value (b : Bool) (r : Reader n) (A : Operator d) (x : Fin n) (u v : ℝ) :
    reward O (.halt b) r A x u v = if r b [] = x then u * mass A else 0 := by
  by_cases h : r b [] = x <;>
    simp [reward,correct,calls,variableKrausEventMass,variableKrausExpectedQueries,
      variableKrausMixedTraces,h,mixedMass,mass]

/-- Executing an input-independent gate costs no membership call. -/
theorem free (G : Operator d) (r : Reader n) (A : Operator d) (x : Fin n) (u v : ℝ) :
    reward O (.step (.gate G) P) r A x u v = reward O P r (G*A) x u v := by
  simp only [reward,correct,calls,variableKrausEventMass,variableKrausExpectedQueries,
    variableKrausMixedTraces,List.map_map,Function.comp_def,branch,mixedMass]

/-- Charge one membership call to the part of the input reaching this node. -/
theorem paid (ho : O ∈ unitaryGroup (Fin d) ℂ) (hp : variableKrausWellFormed P)
    (r : Reader n) (A : Operator d) (x : Fin n) (u v : ℝ) :
    reward O (.step .query P) r A x u v = v*mass A + reward O P r (O*A) x u v := by
  simp only [reward,correct,variableKrausEventMass,variableKrausMixedTraces,
    List.map_map,Function.comp_def,branch,mixedMass,calls_query ho hp]
  ring

/-- Measurement children carry their actual subnormalized densities. -/
theorem observed {s : ℕ} (K : Fin s → Operator d)
    (next : Fin s → VariableKrausCircuit d) (r : Reader n) (A : Operator d)
    (x : Fin n) (u v : ℝ) :
    reward O (.instrument s K next) r A x u v =
      ∑ i, reward O (next i) (record r i) (K i*A) x u v := by
  simp only [reward,correct,calls,record,variableKrausEventMass,variableKrausExpectedQueries,
    variableKrausMixedTraces,branch,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,List.map_map,Function.comp_def,mixedMass,sum_add_distrib,← Finset.mul_sum]
  rfl

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
