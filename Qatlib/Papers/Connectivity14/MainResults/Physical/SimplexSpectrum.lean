/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexGram
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexPrinted
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexGap
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexConnectivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact seven-dimensional characteristic polynomial and full-graph gaps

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

open Polynomial

/-- The displayed eigenvectors exhaust the quotient, including both
pairs of repeated eigenvalues. -/
theorem diagonalize (hm : 3 ≤ m) :
    (modes m)⁻¹ * quotient m * modes m = diagonal (list m) := by
  rw [Matrix.mul_assoc,modes_eq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (independent hm),
    Matrix.one_mul]

/-- Characteristic polynomial with the seven prescribed roots, counted
with multiplicity. -/
theorem factors (hm : 3 ≤ m) :
    (seven m).charpoly = ∏ i : Fin 7, (X - C (list m i)) := by
  rw [similar hm,← charpoly_diagonal,← diagonalize hm,charpoly_mul_comm,
    ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (independent hm),Matrix.one_mul]

/-- Factored form in the literal coordinates of the supplemental matrix. -/
theorem characteristic (hm : 3 ≤ m) :
    (printed m (Real.sqrt ((m:ℝ)-1)) (Real.sqrt ((m:ℝ)-2))).charpoly =
    X * (X-1)^2 * (X-C (m:ℂ)) * (X-C ((m:ℂ)+1))^2 * (X-C ((m:ℂ)+2)) := by
  rw [← exact_matrix hm,factors hm]
  simp only [list,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,map_zero,map_one]
  ring

/-- The physical graph and its seven-dimensional sector have consistent
spectral gaps. The full-graph proof separately excludes all missing lower
modes and proves both minimum cut statements. -/
theorem complete (hm : 3 ≤ m) (u : Vertex m) :
    Function.Injective (embed u) ∧
    (∀ g, ‖embed u g‖ = ‖g‖ ∧ op (laplacian m) (embed u g) = embed u (op (seven m) g)) ∧
    (seven m).charpoly = (∏ i : Fin 7, (X - C (list m i))) ∧
    Gap (laplacian m) 1 ∧ Gap (normalized (laplacian m) (fun _ => (m:ℝ))) (1/(m:ℝ)) ∧
    vertexConnectivity (adjacency m) m ∧ edgeConnectivity (adjacency m) m := by
  have h : 2 ≤ m := by omega
  exact ⟨embed_injective hm u,fun g => ⟨norm_embed hm u g,intertwine hm u g⟩,
    factors hm,algebraic h,normalized_gap h,cuts h⟩

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
