/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexGraph
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clique sums, regularity and the full simplex Laplacian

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

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- Row sum over one of the original cliques. -/
def row (f : Vertex m → ℂ) (i : Label m) := ∑ j : Arm i, f ⟨i,j⟩

/-- The sum of all rows counts each vertex once. -/
theorem sum_row (f : Vertex m → ℂ) : ∑ i, row f i = ∑ u, f u :=
  (Fintype.sum_sigma f).symm

/-- The block operator duplicates each row sum throughout its clique. -/
theorem blocks_apply (f : Vertex m → ℂ) (u : Vertex m) :
    (blocks m *ᵥ f) u = row f u.1 := by
  rw [mulVec,dotProduct,Fintype.sum_sigma]
  simp only [blocks,Matrix.of_apply,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single u.1]
  · simp [row]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The matching reads the amplitude at the reversed ordered pair. -/
theorem matching_apply (f : Vertex m → ℂ) (u : Vertex m) :
    (matching m *ᵥ f) u = f (flip u) := by
  rw [mulVec,dotProduct]
  simp [matching,ite_mul]

/-- Entrywise formula for the full adjacency. -/
theorem act (f : Vertex m → ℂ) (u : Vertex m) :
    (adjacency m *ᵥ f) u = row f u.1 - f u + f (flip u) := by
  rw [adjacency,add_mulVec,sub_mulVec,one_mulVec,Pi.add_apply,Pi.sub_apply,
    blocks_apply,matching_apply]

/-- The same action on state vectors. -/
theorem at_state (f : Vec m) (u : Vertex m) :
    op (adjacency m) f u = row f.ofLp u.1 - f u + f (flip u) := by
  rw [at_vertex,act]

/-- Constant row sum of the physical adjacency. -/
theorem degree (u : Vertex m) : ∑ v, adjacency m u v = (m:ℂ) := by
  have h := act (fun _ => 1) u
  simpa [mulVec,dotProduct,row,arms] using h

/-- Equivalently, the open neighborhood has exactly M vertices. -/
theorem regular (u : Vertex m) : (neighbors (adjacency m) u).card = m := by
  have he : ∀ v, adjacency m u v = if adjacency m u v ≠ 0 then 1 else 0 := by
    intro v
    rw [entries]
    split <;> simp
  have h := degree u
  rw [Finset.sum_congr rfl (fun v _ => he v),← Finset.sum_filter] at h
  simpa [neighbors] using h

/-- Physical graph Laplacian. -/
def laplacian (m : ℕ) := (m:ℂ) • (1 : Matrix (Vertex m) (Vertex m) ℂ) - adjacency m

/-- No vertex-dependent shift is needed on this regular graph. -/
theorem laplace (f : Vertex m → ℂ) (u : Vertex m) :
    (laplacian m *ᵥ f) u = ((m:ℂ)+1)*f u - row f u.1 - f (flip u) := by
  rw [laplacian,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,act]
  ring

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
