/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two actual search Hamiltonians on the joined cliques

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

/-- Combinatorial Laplacian using the actual degree at every vertex. -/
def laplacian (j : Fin m) :=
  diagonal (fun x => ∑ y, adjacency j x y) - adjacency j

/-- At N=2m the jumping rate of (1) is 1/m. -/
def adjacencySearch (j i : Fin m) :=
  (-(1/(m:ℂ))) • adjacency j - mark (false,i)

/-- The original Laplacian search convention without dropping a
nonconstant diagonal. -/
def laplacianSearch (j i : Fin m) :=
  (1/(m:ℂ)) • laplacian j - mark (false,i)

/-- Bridge vertices have one more neighbor than ordinary vertices. -/
theorem degree (j : Fin m) (v : Vertex m) :
    (∑ w, adjacency j v w) = (m:ℂ)-1 + if v.2 = j then 1 else 0 := by
  rcases v with ⟨p,i⟩
  have ha : (∑ w, block m (p,i) w) = (m:ℂ) := by
    rw [Fintype.sum_prod_type]
    cases p <;> simp [block]
  have hb : (∑ w, bridge j (p,i) w) = if i = j then (1:ℂ) else 0 := by
    by_cases hi : i = j <;> simp [bridge,hi]
  simp only [adjacency, Matrix.add_apply, Matrix.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ha, hb, Matrix.one_apply]
  simp

/-- The degree matrix splits into its common value and the exact
two-endpoint correction. -/
theorem diagonal_form (j : Fin m) :
    diagonal (fun v => ∑ w, adjacency j v w) =
      ((m:ℂ)-1) • (1 : Matrix (Vertex m) (Vertex m) ℂ) + extra j := by
  ext v w
  by_cases h : v = w
  · subst w
    rcases v with ⟨_ | _,i⟩ <;> simp [degree,extra,mark]
  simp [h,extra,mark]

/-- Adjacency search agrees with d=0 in the two-clique equations. -/
theorem adjacency_eq (j i : Fin m) : adjacencySearch j i = generator j i 0 := by
  have he : (ρ m:ℂ)^2 = 1/(m:ℂ) := by
    simpa using congrArg Complex.ofReal (rho_sq m)
  simp [generator,adjacencySearch,he]

/-- A shift of exactly (m−1)/m takes the physical Laplacian search
operator to the d=1 generator. -/
theorem laplacian_eq (j i : Fin m) :
    shifted (laplacianSearch j i) (((m:ℝ)-1)/m) = generator j i 1 := by
  have he : (ρ m:ℂ)^2 = 1/(m:ℂ) := by
    simpa using congrArg Complex.ofReal (rho_sq m)
  unfold shifted laplacianSearch laplacian generator
  rw [diagonal_form,he]
  push_cast
  module

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
