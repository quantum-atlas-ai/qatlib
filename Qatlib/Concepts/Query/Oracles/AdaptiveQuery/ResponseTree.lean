/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Adaptive query trees

A record returns a response at each address. A query selects the next
subtree using that response. The depth bound uses a finite alphabet.
The original declaration namespace is kept for downstream proofs.
-/

namespace Qatlib.Papers.AADistrib26

/-- An adaptive deterministic query tree with finite-alphabet responses and real-valued leaves. -/
inductive ResponseTree (n : ℕ) (α : Type) where
  | leaf (value : ℝ)
  | query (address : Fin n) (branch : α → ResponseTree n α)

/-- Evaluate a tree against a fixed input record. -/
def ResponseTree.eval {n : ℕ} {α : Type} (input : Fin n → α) : ResponseTree n α → ℝ
  | .leaf value => value
  | .query i branch => (branch (input i)).eval input

/-- Bound the number of queries by the maximum number of query nodes on a path. -/
def ResponseTree.depth {n : ℕ} {α : Type} [Fintype α] : ResponseTree n α → ℕ
  | .leaf _ => 0
  | .query _ branch => 1 + Finset.univ.sup (fun a => (branch a).depth)

end Qatlib.Papers.AADistrib26
