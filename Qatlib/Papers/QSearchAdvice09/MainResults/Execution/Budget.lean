/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Expected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accounting for reads, queries, gates and halting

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

namespace Progress
variable {n d : ℕ}

/-- A decoder can inspect both the acceptance bit and the entire
record of measurement outcomes. -/
abbrev Reader (n : ℕ) := Bool → List (ℕ × ℕ) → Fin n

/-- Weight of the correct reports on this branch. -/
def correct (O : Operator d) (P : VariableKrausCircuit d)
    (A : Operator d) (r : Reader n) (x : Fin n) :=
  variableKrausEventMass O P (A*Aᴴ) (fun b w => decide (r b w = x))

/-- Linear estimate for the contribution of one candidate input.
The slack t charges a finite cutoff error independently of the query cost. -/
def budget (m : ℕ) (t : ℝ) (O : Operator d) (P : VariableKrausCircuit d)
    (A : Operator d) (r : Reader n) (x : Fin n) :=
  (1+t)*mass A + ((1+t)/t)*m*(mass A-correct O P A r x) +
    2*Real.sqrt (m-1:ℕ)*calls O P A

variable {O G : Operator d} {P : VariableKrausCircuit d}

/-- At a leaf only the mass of an incorrect label incurs the error charge. -/
theorem halt (m : ℕ) (t : ℝ) (b : Bool) (A : Operator d) (r : Reader n) (x : Fin n) :
    budget m t O (.halt b) A r x =
      (1+t)*mass A + ((1+t)/t)*m*missed x (r b []) A := by
  by_cases h : r b [] = x <;>
    simp [budget,correct,calls,variableKrausEventMass,variableKrausExpectedQueries,
      variableKrausMixedTraces,h,missed,mixedMass,mass]

/-- A known unitary changes neither mass, report nor cost. -/
theorem known (hg : G ∈ unitaryGroup (Fin d) ℂ) (m : ℕ) (t : ℝ)
    (A : Operator d) (r : Reader n) (x : Fin n) :
    budget m t O (.step (.gate G) P) A r x = budget m t O P (G*A) r x := by
  simp only [budget,gate hg,correct,calls,variableKrausEventMass,variableKrausExpectedQueries,
    variableKrausMixedTraces,List.map_map,Function.comp_def,branch,mixedMass]

/-- Only the query part changes when taking an oracle step. -/
theorem oracle (ho : O ∈ unitaryGroup (Fin d) ℂ) (hp : variableKrausWellFormed P)
    (m : ℕ) (t : ℝ) (A : Operator d) (r : Reader n) (x : Fin n) :
    budget m t O (.step .query P) A r x =
      budget m t O P (O*A) r x + 2*Real.sqrt (m-1:ℕ)*mass A := by
  simp only [budget,gate ho,correct,variableKrausEventMass,variableKrausMixedTraces,
    List.map_map,Function.comp_def,branch,mixedMass,calls_query ho hp]
  ring

/-- Reading an instrument outcome prepends it to the final record.
All summands are weighted by their actual reached masses. -/
theorem read {s : ℕ} {K : Fin s → Operator d} (hk : ∑ i, (K i)ᴴ * K i = 1)
    (next : Fin s → VariableKrausCircuit d) (m : ℕ) (t : ℝ)
    (A : Operator d) (r : Reader n) (x : Fin n) :
    budget m t O (.instrument s K next) A r x =
      ∑ i, budget m t O (next i) (K i*A) (fun b w => r b ((s,i.val)::w)) x := by
  simp only [budget,correct,calls,variableKrausEventMass,variableKrausExpectedQueries,
    variableKrausMixedTraces,branch,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,List.map_map,Function.comp_def,mixedMass,sum_add_distrib,
    ← Finset.mul_sum,sum_sub_distrib,split hk]

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
