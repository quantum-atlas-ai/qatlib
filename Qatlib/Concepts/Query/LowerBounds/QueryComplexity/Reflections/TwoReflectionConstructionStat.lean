/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Qatlib.Foundations.Information.Instruments.InstrumentCore.ProjectiveMeasurement
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.Reflections.SpanProgramGraph

@[expose] public section

/-!
# Two-reflection construction contract

Defines `TwoReflectionConstruction`, the conjunction of Hermitian graph adjacency, orthogonal
input projectors, phase-oracle descriptions of their reflections, and existence of an orthogonal
projector onto the adjacency kernel.

The contract separates this finite-matrix construction from its proof in the reflection-query
setting of [Reichardt2011].

## Main statements

* `TwoReflectionConstruction`: specifies the graph and projector data needed to form the
  reflection product.

## References

* [Reichardt, 2011][Reichardt2011]
-/

open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery

namespace Qatlib.Concepts.QueryComplexity.Reflections

open Matrix
open scoped BigOperators

/-- The construction contract asserting Hermitian graph adjacency, orthogonal input projections
with phase-oracle reflections, and existence of an orthogonal projector onto the adjacency
kernel. -/
def TwoReflectionConstruction : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (n m : ℕ)
    (input : X → Fin n → Bool) (f : X → Bool) (v : X → Fin n → Fin m → ℂ) (W : ℝ),
    (adjacency input f v W)ᴴ = adjacency input f v W ∧
    (∀ x : X, IsOrthogonalProjector (pixProj (m := m) input f x)) ∧
    (∀ x : X, (2 : ℂ) • pixProj (m := m) input f x
        - (1 : Matrix (Vertex X f n m) (Vertex X f n m) ℂ)
        = PhaseOracle (fun l => match l with
          | Sum.inl _ => false
          | Sum.inr c => complementMark input f x c)) ∧
    (∃ Δ : Matrix (Vertex X f n m) (Vertex X f n m) ℂ,
      IsOrthogonalProjector Δ ∧
      ∀ z : QState (Vertex X f n m),
        adjacency input f v W *ᵥ z = 0 ↔ Δ *ᵥ z = z)

end Qatlib.Concepts.QueryComplexity.Reflections
