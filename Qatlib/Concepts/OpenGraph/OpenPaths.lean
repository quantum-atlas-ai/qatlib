/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Logic.Relation

/-!
# Open-edge connectivity and replacement

[Cornelissen2026GraphComposition], Section 4.2. The relation follows
the undirected host graph using edges whose local program accepts.
Local routing and projection certificates transfer open connectivity
between a host and an expanded network.
-/

@[expose] public section

namespace Qatlib.Concepts.OpenGraph.OpenPaths

/-- An undirected edge set given a reference direction for each edge. -/
structure EdgeNetwork (V E : Type) where
  tail : E → V
  head : E → V

/-- Each open edge can be traversed in either direction. -/
def OpenAdj {V E : Type} (network : EdgeNetwork V E) (openEdge : E → Prop)
    (x y : V) : Prop :=
  ∃ e, openEdge e ∧
    ((x = network.tail e ∧ y = network.head e) ∨ (x = network.head e ∧ y = network.tail e))

/-- Terminals are connected by a finite open-edge walk. -/
def OpenConnected {V E : Type} (network : EdgeNetwork V E) (openEdge : E → Prop)
    (source sink : V) : Prop :=
  Relation.ReflTransGen (OpenAdj network openEdge) source sink

/-- Replacing each open adjacency by a certified open walk preserves
connectivity of all terminal pairs. -/
theorem lift_open_connection {V E V' E' : Type}
    (host : EdgeNetwork V E) (expanded : EdgeNetwork V' E')
    (hostOpen : E → Prop) (expandedOpen : E' → Prop) (vertexMap : V → V')
    (route : ∀ ⦃u v⦄, OpenAdj host hostOpen u v →
      OpenConnected expanded expandedOpen (vertexMap u) (vertexMap v))
    {s t : V} (path : OpenConnected host hostOpen s t) :
    OpenConnected expanded expandedOpen (vertexMap s) (vertexMap t) := by
  change Relation.ReflTransGen (OpenAdj host hostOpen) s t at path
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ adjacent ih => exact Relation.ReflTransGen.trans ih (route adjacent)

/-- A routing map and a projecting map that is inverse on host vertices give
exact equivalence of host and replacement-network terminal connectivity. -/
theorem open_connection_iff_replacement {V E V' E' : Type}
    (host : EdgeNetwork V E) (expanded : EdgeNetwork V' E')
    (hostOpen : E → Prop) (expandedOpen : E' → Prop)
    (embed : V → V') (project : V' → V)
    (preserved : ∀ u, project (embed u) = u)
    (route : ∀ ⦃u v⦄, OpenAdj host hostOpen u v →
      OpenConnected expanded expandedOpen (embed u) (embed v))
    (collapse : ∀ ⦃u v⦄, OpenAdj expanded expandedOpen u v →
      OpenConnected host hostOpen (project u) (project v))
    (s t : V) :
    OpenConnected expanded expandedOpen (embed s) (embed t) ↔ OpenConnected host hostOpen s t := by
  constructor
  · intro path
    simpa only [preserved] using
      (lift_open_connection expanded host expandedOpen hostOpen project collapse path)
  · exact lift_open_connection host expanded hostOpen expandedOpen embed route

end Qatlib.Concepts.OpenGraph.OpenPaths
