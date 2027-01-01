/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical vertices of the first-order truncated simplex

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

/-- The M+1 original labels of the simplex. -/
abbrev Label (m : ℕ) := Fin (m+1)

/-- A vertex in clique i carries the label of one other clique. -/
abbrev Arm (i : Label m) := {j : Label m // j ≠ i}

/-- The whole graph consists of ordered pairs of distinct labels. -/
abbrev Vertex (m : ℕ) := Σ i : Label m, Arm i

/-- State on the whole graph. -/
abbrev Vec (m : ℕ) := EuclideanSpace ℂ (Vertex m)

variable {i j : Label m} {u v : Vertex m}

/-- Each clique has exactly M vertices. -/
theorem arms (i : Label m) : Fintype.card (Arm i) = m := by
  simp [Arm,Label,Fintype.card_subtype_compl (fun j => j = i)]

/-- The number N of vertices used in the runtime calculation. -/
theorem card (m : ℕ) : Fintype.card (Vertex m) = m*(m+1) := by
  simp [Vertex,Label,Fintype.card_sigma,Nat.mul_comm]

/-- Explicit vertex with clique i and outgoing label j. -/
def node (h : j ≠ i) : Vertex m := ⟨i,j,h⟩

/-- Two vertices agree exactly when their two labels agree. -/
theorem same : u = v ↔ u.1 = v.1 ∧ u.2.val = v.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases u with ⟨i,j,h⟩
    rcases v with ⟨p,q,k⟩
    rintro ⟨rfl,rfl⟩
    rfl

/-- Unique inter-clique neighbor. -/
def flip (u : Vertex m) : Vertex m := ⟨u.2.val,u.1,u.2.property.symm⟩

/-- Every inter-clique edge is paired with its reverse. -/
theorem flip_flip (u : Vertex m) : flip (flip u) = u := rfl

/-- Each inter-clique edge goes to a different clique. -/
theorem flip_ne (u : Vertex m) : (flip u).1 ≠ u.1 := u.2.property

/-- The matching has no loops. -/
theorem flip_self (u : Vertex m) : flip u ≠ u :=
  fun h => flip_ne u (congrArg Sigma.fst h)

/-- Reversibility of the matching. -/
theorem flip_iff : u = flip v ↔ v = flip u :=
  ⟨fun h => by rw [h,flip_flip],fun h => by rw [h,flip_flip]⟩

/-- The matching is a permutation. -/
def reversal (m : ℕ) : Equiv.Perm (Vertex m) :=
  ⟨flip,flip,flip_flip,flip_flip⟩

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
