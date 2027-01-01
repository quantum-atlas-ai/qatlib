/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexQuotient
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restriction in the normalized physical basis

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

/-- Diagonal square-root change from per-vertex data to the normalized
superpositions in the paper. -/
def change (m : ℕ) : Matrix (Fin 7) (Fin 7) ℂ :=
  diagonal (fun k => (Real.sqrt (sizes m k):ℂ))

/-- Inverse normalization of the cell amplitudes. -/
def unscale (m : ℕ) : Matrix (Fin 7) (Fin 7) ℂ :=
  diagonal (fun k => (Real.sqrt (sizes m k):ℂ)⁻¹)

/-- The seven-by-seven Laplacian in the normalized basis of Fig. 3. -/
def seven (m : ℕ) := change m * quotient m * unscale m

/-- The diagonal similarity is nonsingular for M ≥ 3. -/
theorem inverse (hm : 3 ≤ m) : unscale m * change m = 1 := by
  rw [unscale,change,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext k
  have hp := sizes_pos hm k
  exact inv_mul_cancel₀ (by positivity)

/-- The normalized and unnormalized coordinates have the same spectrum,
including algebraic multiplicities. -/
theorem similar (hm : 3 ≤ m) : (seven m).charpoly = (quotient m).charpoly := by
  rw [seven,charpoly_mul_comm,← Matrix.mul_assoc,inverse hm,Matrix.one_mul]

/-- Coordinate expression of the physical embedding. -/
theorem embed_coord (u : Vertex m) (g : EuclideanSpace ℂ (Fin 7)) :
    (embed u g).ofLp = pull u (unscale m *ᵥ g.ofLp) := by
  funext v
  rw [pull,unscale,mulVec_diagonal]
  rfl

/-- Exact action on the seven-dimensional subspace, using all M(M+1)
vertices of the original graph. -/
theorem intertwine (hm : 3 ≤ m) (u : Vertex m) (g : EuclideanSpace ℂ (Fin 7)) :
    op (laplacian m) (embed u g) = embed u (op (seven m) g) := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM,embed_coord,embed_coord,Matrix.ofLp_toEuclideanCLM,
    restrict,mulVec_mulVec,mulVec_mulVec,seven]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,inverse hm,Matrix.one_mul]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
