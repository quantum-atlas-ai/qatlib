/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexCells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual restriction of the Laplacian to the seven classes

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

/-- Unnormalized amplitudes on the seven cells. -/
def pull (u : Vertex m) (g : Fin 7 → ℂ) (v : Vertex m) := g (cell u v)

/-- Laplacian on per-vertex amplitudes, prior to the diagonal change
to the normalized basis in the supplement. -/
def quotient (m : ℕ) : Matrix (Fin 7) (Fin 7) ℂ :=
  !![m, 1-(m:ℂ), -1, 0, 0, 0, 0;
    -1, 2, 0, 0, -1, 0, 0;
    -1, 0, m, 1-(m:ℂ), 0, 0, 0;
    0, 0, -1, 2, 0, -1, 0;
    0, -1, 0, 0, m, -1, 2-(m:ℂ);
    0, 0, 0, -1, -1, m, 2-(m:ℂ);
    0, 0, 0, 0, -1, -1, 2]

/-- A class row of the restricted matrix evaluated without sums. -/
def result (m : ℕ) (g : Fin 7 → ℂ) : Fin 7 → ℂ :=
  ![(m:ℂ)*g 0+(1-m)*g 1-g 2, 2*g 1-g 0-g 4,
    (m:ℂ)*g 2+(1-m)*g 3-g 0, 2*g 3-g 2-g 5,
    (m:ℂ)*g 4-g 1-g 5+(2-m)*g 6, (m:ℂ)*g 5-g 3-g 4+(2-m)*g 6,
    2*g 6-g 4-g 5]

/-- The seven rows are exactly the quotient matrix. -/
theorem result_eq (m : ℕ) (g : Fin 7 → ℂ) :
    quotient m *ᵥ g = result m g := by
  funext k
  fin_cases k <;> simp [quotient,mulVec,dotProduct,Fin.sum_univ_succ,result] <;> ring

/-- Intertwining with the physical combinatorial Laplacian. -/
theorem restrict (u : Vertex m) (g : Fin 7 → ℂ) :
    laplacian m *ᵥ pull u g = pull u (quotient m *ᵥ g) := by
  funext v
  have hs : row (pull u g) v.1 = aggregate u g v.1 := aggregate_eq _ _ _
  rw [laplace,hs,result_eq]
  have hn := u.2.property
  have hv := v.2.property
  by_cases h : v.1 = u.1
  · have hne : v.2.val ≠ u.1 := h ▸ hv
    by_cases hv' : v.2.val = u.2.val
    · simp [pull,cell,aggregate,flip,h,hv',hn,result]
      ring
    · simp [pull,cell,aggregate,flip,h,hv',hne,result]
      ring
  by_cases h' : v.1 = u.2.val
  · have hne : v.2.val ≠ u.2.val := h' ▸ hv
    by_cases hv' : v.2.val = u.1
    · simp [pull,cell,aggregate,flip,h',hv',hn,result]
      ring
    · simp [pull,cell,aggregate,flip,h',hv',hne,hn,result]
      ring
  by_cases hv' : v.2.val = u.1
  · simp [pull,cell,aggregate,flip,h,h',hv',result]
    ring
  by_cases hk : v.2.val = u.2.val
  · simp [pull,cell,aggregate,flip,h,h',hk,hn,result]
    ring
  simp [pull,cell,aggregate,flip,h,h',hv',hk,result]
  ring

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
