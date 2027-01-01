/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real query accounting on the Kraus execution tree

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

/-- Weight of the terminal traces of a subnormalized run. -/
def leaves (O : Operator d) (P : VariableKrausCircuit d) (A : Operator d) :=
  ((variableKrausMixedTraces O P (A*Aᴴ)).map mixedMass).sum

/-- The circuit terminates with its entire input mass, even at branches
with zero mass. No conditioning on a nonzero probability is needed. -/
theorem all_leaves {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    {P : VariableKrausCircuit d} (hp : variableKrausWellFormed P) (A : Operator d) :
    leaves O P A = mass A := by
  induction P generalizing A with
  | halt b => simp [leaves,variableKrausMixedTraces,mixedMass,mass]
  | step c P ih =>
    cases c with
    | gate G =>
      have hg := (ih hp.2 (G*A)).trans (gate hp.1 A)
      simpa only [leaves,variableKrausMixedTraces,branch,List.map_map,
        Function.comp_def,mixedMass] using! hg
    | query =>
      have hg := (ih hp (O*A)).trans (gate ho A)
      simpa only [leaves,variableKrausMixedTraces,branch,List.map_map,
        Function.comp_def,mixedMass] using! hg
  | instrument s K next ih =>
    rw [← split hp.1 A]
    simp only [leaves,variableKrausMixedTraces,branch,List.map_flatten,List.sum_flatten,
      List.map_ofFn,List.sum_ofFn,List.map_map,Function.comp_def,mixedMass]
    refine sum_congr rfl (fun i _ => ?_)
    exact ih i (hp.2 i) (K i * A)

/-- Counted mixed-state query expectation evaluated on a branch factor. -/
def calls (O : Operator d) (P : VariableKrausCircuit d) (A : Operator d) :=
  variableKrausExpectedQueries O P (A*Aᴴ)

/-- An oracle step charges one unit times its reached mass. -/
theorem calls_query {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    {P : VariableKrausCircuit d} (hp : variableKrausWellFormed P) (A : Operator d) :
    calls O (.step .query P) A = mass A + calls O P (O*A) := by
  have h (l : List (MixedBranchTrace d)) :
      (l.map (fun t => mixedMass t * ((t.queries+1:ℕ):ℝ))).sum =
        (l.map mixedMass).sum + (l.map (fun t => mixedMass t * t.queries)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      push_cast
      ring
  have he := (all_leaves ho hp (O*A)).trans (gate ho A)
  rw [← he]
  simp only [calls,variableKrausExpectedQueries,variableKrausMixedTraces,List.map_map,
    Function.comp_def,branch,leaves]
  exact h _

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
