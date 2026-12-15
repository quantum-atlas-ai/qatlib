/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.Proposition2Defs

@[expose] public section

/-!
# Walk-with-data circuit specification

Defines `Proposition2WalkSpec.expected`, the four-update implementation contract for the MNRS
walk with data [MagniezNayakRolandSantha2011]. Given forward and reversed-chain preparation
isometries, it asks for a labelled circuit realizing the product of the two associated subspace
reflections.

## Main statements

* `expected`: The walk-with-data contract requiring a circuit equal to the product of the two
  prepared-subspace reflections, with four updates, two zero-register reflections, and accounted
  cost `4 • U` [Magniez et al., Proposition 2][MagniezNayakRolandSantha2011].

## References

* [Magniez et al., 2011][MagniezNayakRolandSantha2011]
-/

open scoped BigOperators

open Qatlib.Concepts.WalkSearch.MnrsAmplify

namespace Qatlib.Concepts.WalkSearch.MnrsAmplify.Proposition2Spec
/-- The walk-with-data contract requiring a circuit equal to the product of the two
prepared-subspace reflections, with four updates, two zero-register reflections, and
accounted cost `4 • U` [Magniez et al., Proposition 2][MagniezNayakRolandSantha2011]. -/
def expected : Prop :=
  (∀ (X : Type*) (D : Type*) (C : Type*)
    [Fintype X] [DecidableEq X] [DecidableEq D] [AddCommMonoid C]
    (zeroX : X) (zeroD : D) (d : X → D)
    (P : Matrix X X ℝ) (π : X → ℝ) (U : C),
  d zeroX = zeroD →
  (∀ x y, 0 ≤ P x y) →
  (∀ x, (∑ y : X, P x y) = 1) →
  (∀ x y, Relation.ReflTransGen (fun a b : X => 0 < P a b) x y) →
  (∀ x, 0 < π x) →
  (∑ x : X, π x) = 1 →
  (∀ y, (∑ x : X, π x * P x y) = π y) →
  let Pstar : Matrix X X ℝ := fun y x => π x * P x y / π y;
  let Xd : Type _ := Set.range (fun x : X => (x, d x));
  let label : X → Xd := Set.rangeFactorization (fun x : X => (x, d x));
  let Hd := EuclideanSpace ℂ (Xd × Xd);
  let ket : X → X → Hd := fun x y =>
    EuclideanSpace.single (label x, label y) (1 : ℂ);
  let a : X → Hd := fun x =>
    ∑ y : X, (Real.sqrt (P x y) : ℂ) • ket x y;
  let b : X → Hd := fun y =>
    ∑ x : X, (Real.sqrt (Pstar y x) : ℂ) • ket x y;
  let A : Submodule ℂ Hd := Submodule.span ℂ (Set.range a);
  let B : Submodule ℂ Hd := Submodule.span ℂ (Set.range b);
  let ZR : Submodule ℂ Hd :=
    Submodule.span ℂ (Set.range (fun x : X => ket x zeroX));
  let ZL : Submodule ℂ Hd :=
    Submodule.span ℂ (Set.range (fun y : X => ket zeroX y));
  ∀ (UA UB : Hd ≃ₗᵢ[ℂ] Hd),
    (∀ x, UA (ket x zeroX) = a x) →
    (∀ y, UB (ket zeroX y) = b y) →
    let gates : Fin 6 → (Hd ≃ₗᵢ[ℂ] Hd) :=
      ![UA.symm, ZR.reflection, UA, UB.symm, ZL.reflection, UB];
    ∃ circuit : List (Fin 6),
      (∀ v : Hd,
        mnrsWalkRun (fun i => (gates i : Hd → Hd)) circuit v =
          B.reflection (A.reflection v)) ∧
      mnrsWalkUpdateCount circuit = 4 ∧
      mnrsWalkZeroCount circuit = 2 ∧
      mnrsWalkAccountedCost U circuit = (4 : ℕ) • U)
end Qatlib.Concepts.WalkSearch.MnrsAmplify.Proposition2Spec
