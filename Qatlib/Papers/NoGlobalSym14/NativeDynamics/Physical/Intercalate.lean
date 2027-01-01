/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Board
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cell and line invariants from intercalates

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

/-- Retain coordinate i of x and take the other two from y. -/
def splice (x y : Fin 3 → A) (i j : Fin 3) : A :=
  if j = i then x i else y j

/-- An intercalate through a given cell has one alternative label per
direction. The other three cells are its single-coordinate splices. -/
def alternative (L : Board A) (x y : Fin 3 → A) :=
  (∀ i, y i ≠ x i) ∧ ∀ i, L.valid (splice x y i)

/-- Number of subsquares of order two containing a particular cell. -/
def score (L : Board A) (x : Fin 3 → A) :=
  Nat.card {y // alternative L x y}

/-- Histogram of cell scores on a specified line. -/
def hist (L : Board A) (i : Fin 3) (a : A) (d : ℕ) :=
  Nat.card {x : Line L i a // score L x.val.val = d}

/-- The histograms identify all individual lines across all three classes. -/
def Separates (L : Board A) :=
  ∀ i a j b, hist L i a = hist L j b → i = j ∧ a = b

/-- Every graph automorphism fixes every vertex. -/
def Rigid (L : Board A) :=
  ∀ (f : graph L ≃g graph L) (x : Cell L), f x = x

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
