/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryWordCore.QueryMachinery.AcceptancePolynomial
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.OrAndSearchUpper

@[expose] public section

open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.OrAndSearchUpperCoreRegression

/-! The distinction between a first solution, no solution, and being unable to
answer, together with the minima over one and the same class of actual
programs. -/
set_option autoImplicit false
namespace OrAndSearchUpperRegression
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod.OrAndSearchUpper
example (x : Fin 0 → Bool) : firstMarked 0 x=none := rfl

example : firstMarked 5 (fun i => decide (i.val=1 ∨ i.val=4))=some 1 := by decide

example : firstMarked 4 (fun _ => false)=none := by decide

example (m : ℕ) : firstMarked (m+1) (fun _ => true)=some 0 := by simp [firstMarked]

example (n : ℕ) (x : Fin n → Bool) (j : Fin n) (h : firstMarked n x=some j) :
    x j=true ∧ ∀ i,i.val < j.val → x i=false := firstMarked_some x j h

example (m : ℕ) (x : Fin (m+1) → Bool) :
    decodedProbability (positiveSearch m) x (some (firstMarked (m+1) x))=1 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (positiveSearch m).base.circuit=m+1 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.GateCount (positiveSearch m).base.circuit=3*(m+1) :=
  ⟨positiveSearch_first m x,(positiveSearch_counts m).1,(positiveSearch_counts m).2⟩

/-- When several solutions exist, the smallest marked index is returned; this
is a Born event of the actual final state. -/
example : decodedProbability (positiveSearch 4) (fun i => decide (i.val=1 ∨ i.val=4)) (some (some 1))=1 := by
  have h := positiveSearch_first 4 (fun i => decide (i.val=1 ∨ i.val=4))
  have hf : firstMarked 5 (fun i => decide (i.val=1 ∨ i.val=4))=some 1 := by decide
  simpa only [hf] using h

/-- A confirmed no-solution (the inner none) is not the same as being unable
to answer (the outer none). -/
example (m : ℕ) : decodedProbability (positiveSearch m) (fun _ => false) (some none)=1 ∧
    decodedProbability (positiveSearch m) (fun _ => false) none=0 := by
  constructor
  · simpa only [(firstMarked_none (fun _ : Fin (m+1) => false)).2 (by simp)] using
      positiveSearch_first m (fun _ => false)
  · exact positiveSearch_not_inconclusive m (fun _ => false)

example (x : Fin 0 → Bool) : decodedProbability zeroSearch x (some none)=1 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount zeroSearch.base.circuit=0 := ⟨zeroSearch_none x,rfl⟩

example (n : ℕ) (strict : Bool) : Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum strict (@orValue n)=n ∧
    Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.zeroErrorMinimum strict (@andValue n)=n ∧ searchZeroErrorMinimum strict n=n :=
  ⟨or_zeroErrorMinimum n strict,and_zeroErrorMinimum n strict,search_zeroErrorMinimum n strict⟩

example : Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.exactMinimum (@orValue 0)=0 ∧ Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.exactMinimum (@andValue 0)=0 ∧ searchExactMinimum 0=0 :=
  ⟨or_exactMinimum 0,and_exactMinimum 0,search_exactMinimum 0⟩

example (n : ℕ) {W : Type} [Fintype W] [DecidableEq W] (P : SearchProgram n W)
    (h : SearchZeroError false P) : n ≤ Qatlib.Foundations.QueryWordCore.Circuit.QueryCount P.base.circuit := search_zeroError_lower false P h

example (n : ℕ) {W : Type} [Fintype W] [DecidableEq W] (P : SearchProgram n W)
    (h : SearchZeroError true P) (x : Fin n → Bool) : decodedProbability P x none < (1:ℝ)/2 :=
  ((search_zeroError_inconclusive true P).mp h x).2

/-- Negating the input inserts a fixed X for each query; the extra gate count
is paid and the query count is preserved. -/
example {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (C : Qatlib.Foundations.QueryWordCore.Circuit.Circuit (Qatlib.Concepts.QueryWordCore.QueryMachinery.PolynomialWorkspace I W)) (hC : Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit C) :
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Complement.complementQueries C)=Qatlib.Foundations.QueryWordCore.Circuit.QueryCount C ∧
    Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Complement.complementQueries C)=Qatlib.Foundations.QueryWordCore.Circuit.GateCount C+Qatlib.Foundations.QueryWordCore.Circuit.QueryCount C ∧
    Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit (Complement.complementQueries C) :=
  ⟨Complement.complementQueries_queryCount C,Complement.complementQueries_gateCount C,
    Complement.complementQueries_unitary C hC⟩

end OrAndSearchUpperRegression

end QatlibTests.OrAndSearchUpperCoreRegression
