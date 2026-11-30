/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.ClassicalQuery
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.BooleanQueryMinimumBounds
public import QatlibTests.OrAndSearchUpperCoreRegression

@[expose] public section

open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.BooleanQueryMinimumCoreRegression
open QatlibTests.OrAndSearchUpperCoreRegression.OrAndSearchUpperRegression
open QatlibTests.OrAndSearchUpperCoreRegression
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BoolQueryTree

/-! Minimization, zero-variable, and nonconstant consumers of the same actual clean query model. -/
namespace BooleanQueryMinimum
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DecisionTrees
open scoped Classical
set_option autoImplicit false
noncomputable section

def bit : (Fin 1→Bool)→Bool := fun x => x 0

/-- The minima over the full finite workspace; the lower bound rules out any 0-query program, rather than only checking the reader. -/
example : Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.exactMinimum bit=1 ∧ Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.boundedMinimum bit=1 ∧
    Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum false bit=1 ∧ Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum true bit=1 := by
  have hl := Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.nonconstant_minima_positive bit (fun _ => false) (fun _ => true) rfl rfl
  have hu := minimum_order_all bit
  omega

example (n : ℕ) (b : Bool) : Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.exactMinimum (fun _ : Fin n→Bool => b)=0 ∧
    Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.boundedMinimum (fun _ : Fin n→Bool => b)=0 := Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.constant_minima b

example (b : Bool) : Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum false (fun _ : Fin 7→Bool => b)=0 ∧
    Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum true (fun _ : Fin 7→Bool => b)=0 :=
  ⟨Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.constant_zeroError_minimum false b,Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.constant_zeroError_minimum true b⟩

example (f : (Fin 0→Bool)→Bool) : Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.exactMinimum f=0 ∧ Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.boundedMinimum f=0 ∧
    Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum false f=0 ∧ Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum true f=0 := Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.empty_minima f

/-- Not an externally paid success label: the same actual matrix word produces the full input basis state at every unknown `x`. -/
example (f : (Fin 3→Bool)→Bool) (x : Fin 3→Bool) :
    Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.output (positiveProgram 2 f) x=Qatlib.Foundations.PureStateMath.Ket ((Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.cleanAddress 3,false),x) ∧
      Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (positiveProgram 2 f).circuit=3 ∧
      Qatlib.Foundations.QueryWordCore.Circuit.GateCount (positiveProgram 2 f).circuit=9 :=
  ⟨Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.positiveProgram_output 2 f x,(Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.positiveProgram_counts 2 f).1,(Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.positiveProgram_counts 2 f).2⟩

example (f : (Fin 3→Bool)→Bool) : Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.Exact (positiveProgram 2 f) f := Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.positiveProgram_exact 2 f

/-- The actual Hadamard execution gives `1/2` on the full inconclusive event, rather than freely assuming a fair distribution. -/
example : MeasureProb
    (Qatlib.Foundations.QueryWordCore.Circuit.Run (TensorGate (1:Matrix Unit Unit ℂ) (1:Matrix Bool Bool ℂ))
      (Coin.circuit []) (TensorState (Qatlib.Foundations.PureStateMath.Ket ()) (Qatlib.Foundations.PureStateMath.Ket false)))
    (Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.Coin.event (∅:Finset Unit) ∅)=(1:ℝ)/2 := by
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.Coin.run]
  simp only [Qatlib.Foundations.QueryWordCore.Circuit.Run]
  rw [Coin.event_mass]
  simp only [Finset.empty_union,Finset.compl_empty]
  rw [show MeasureProb (Qatlib.Foundations.PureStateMath.Ket ()) ∅=0 from by simp [MeasureProb],zero_add]
  rw [measureProb_univ (normalized_ket ())]

example (f : (Fin 3→Bool)→Bool) :
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (guessProgram (positiveProgram 2 f) (positiveProgram 2 f).acceptᶜ).circuit=3 ∧
      Qatlib.Foundations.QueryWordCore.Circuit.GateCount (guessProgram (positiveProgram 2 f) (positiveProgram 2 f).acceptᶜ).circuit=10 := by
  have h := Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.guessProgram_counts (positiveProgram 2 f) (positiveProgram 2 f).acceptᶜ
  simpa only [(Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.positiveProgram_counts 2 f).1,(Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.positiveProgram_counts 2 f).2] using h

example (f : (Fin 3→Bool)→Bool) :
    Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.Bounded (guessProgram (positiveProgram 2 f) (positiveProgram 2 f).acceptᶜ) f :=
  Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroError_guess_bounded _ _ f (exact_zeroError false _ f (Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.positiveProgram_exact 2 f))

example (n : ℕ) (f : (Fin n→Bool)→Bool) :
    Qatlib.Concepts.QueryComplexity.DegreeMethod.exactDegree f≤2*Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.exactMinimum f ∧
      Qatlib.Concepts.QueryComplexity.DegreeMethod.approxDegree f≤2*Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.boundedMinimum f := Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.minimum_degree_bounds f

example (n : ℕ) (f : (Fin n→Bool)→Bool) :
    ∃t : BoolQueryTree (Fin n) Bool, (∀x,(BoolQueryTree.Run x t).1=f x) ∧
      t.MaxQueries≤4096*Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.boundedMinimum f^6 := minimum_classical_tree f

example (n : ℕ) (f : (Fin n→Bool)→Bool) (strict : Bool) :
    blockSensitivity f≤16*Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum strict f^2 ∧
      deterministicQueryComplexity f≤4096*Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum strict f^6 :=
  ⟨(zeroError_minimum_bounds strict f).2.1,(zeroError_minimum_bounds strict f).2.2.2⟩

/-- The bounds of the empty-variable classical consumer come from a genuine halt tree, with cost exactly `0`. -/
example (f : (Fin 0→Bool)→Bool) :
    (∀x,(BoolQueryTree.Run x (BoolQueryTree.halt (f Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.emptyInput))).1=f x) ∧
      (BoolQueryTree.halt (f Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.emptyInput) : BoolQueryTree (Fin 0) Bool).MaxQueries=0 :=
  constant_halt_tree f (f Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.emptyInput) (congrFun (Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.empty_function_constant f))

end
end BooleanQueryMinimum

end QatlibTests.BooleanQueryMinimumCoreRegression
