/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact adjacency, bridge and oracle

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

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- All pairs in the same clique, including the diagonal. -/
def block (m : ℕ) : Matrix (Vertex m) (Vertex m) ℂ :=
  Matrix.of fun v w => if v.1 = w.1 then 1 else 0

/-- Single connecting edge at coordinate j in both copies. -/
def bridge (j : Fin m) : Matrix (Vertex m) (Vertex m) ℂ :=
  Matrix.of fun v w => if v.2 = j ∧ w = (!v.1,j) then 1 else 0

/-- The exact adjacency on the physical vertices, without self loops. -/
def adjacency (j : Fin m) := block m - 1 + bridge j

/-- Diagonal correction for the two endpoints of the bridge. -/
def extra (j : Fin m) := mark (false,j) + mark (true,j)

/-- The adjacency walk is q=0. Taking q=1 includes both degree
corrections of the combinatorial Laplacian after removal of a scalar. -/
def generator (j i : Fin m) (q : ℝ) :=
  (-((ρ m:ℂ)^2)) • (adjacency j - (q:ℂ) • extra j) - mark (false,i)

/-- Symmetry of the disjoint clique blocks. -/
theorem block_symm (m : ℕ) : (block m).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro v w
  simp [block,eq_comm]

/-- The two oriented entries of the undirected bridge. -/
theorem bridge_symm (j : Fin m) : (bridge j).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨_ | _,v⟩ ⟨_ | _,w⟩ <;> simp [bridge,and_comm]

/-- The full search Hamiltonian is Hermitian. -/
theorem hermitian (j i : Fin m) (q : ℝ) : (generator j i q).IsHermitian := by
  have ha := ((block_symm m).sub Matrix.isHermitian_one).add (bridge_symm j)
  have hd := (mark_hermitian (false,j)).add (mark_hermitian (true,j))
  have hr : IsSelfAdjoint (q:ℂ) := by simp [IsSelfAdjoint,RCLike.star_def]
  have hc : IsSelfAdjoint (-((ρ m:ℂ)^2)) := by simp [IsSelfAdjoint,RCLike.star_def]
  exact ((ha.sub (hd.smul hr)).smul hc).sub (mark_hermitian _)

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
