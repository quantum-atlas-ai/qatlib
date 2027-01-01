/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clique and bridge actions on physical amplitudes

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

/-- A full clique block reads the sum of the amplitudes on its own side. -/
theorem block_action (v : Vec m) (p : Bool) (j : Fin m) :
    op (block m) v (p,j) = ∑ i, v (p,i) := by
  rw [at_vertex,mulVec,dotProduct,Fintype.sum_prod_type]
  simp [block,ite_mul]

/-- Only the bridge endpoints communicate between cliques. -/
theorem bridge_action (v : Vec m) (p : Bool) (i j : Fin m) :
    op (bridge j) v (p,i) = if i = j then v (!p,j) else 0 := by
  rw [at_vertex,mulVec,dotProduct]
  by_cases hi : i = j <;> simp [bridge,hi,ite_mul]

/-- The extra degree of the two endpoints acts diagonally. -/
theorem extra_action (v : Vec m) (p : Bool) (i j : Fin m) :
    op (extra j) v (p,i) = if i = j then v (p,j) else 0 := by
  cases p <;>
    simp [extra,map_add,mark_value,PiLp.smul_apply,ket_at]

/-- A clique-uniform vector has block eigenvalue m. -/
theorem block_side (m : ℕ) (p : Bool) :
    op (block m) (side m p) = (m:ℂ) • side m p := by
  ext ⟨q,i⟩
  rw [block_action,PiLp.smul_apply]
  simp [coord]

/-- A basis input spreads uniformly over the indicated side under
the unnormalized block. The formula is scaled by the jumping rate. -/
theorem block_basis (m : ℕ) (p : Bool) (i : Fin m) :
    (ρ m:ℂ)^2 • op (block m) (ket (p,i)) = (ρ m:ℂ) • side m p := by
  ext ⟨q,j⟩
  rw [PiLp.smul_apply,block_action,PiLp.smul_apply]
  by_cases h : q = p <;> simp [ket_at,h,coord,sq]

/-- The bridge sends the small endpoint amplitude to the opposite endpoint. -/
theorem bridge_side (p : Bool) (j : Fin m) :
    op (bridge j) (side m p) = (ρ m:ℂ) • ket (!p,j) := by
  ext ⟨q,i⟩
  rw [bridge_action,PiLp.smul_apply,ket_at]
  cases p <;> cases q <;> simp [coord]

/-- The degree correction selects the endpoint of the populated clique. -/
theorem extra_side (p : Bool) (j : Fin m) :
    op (extra j) (side m p) = (ρ m:ℂ) • ket (p,j) := by
  ext ⟨q,i⟩
  rw [extra_action,PiLp.smul_apply,ket_at]
  by_cases h : q = p <;> simp [coord,h]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
