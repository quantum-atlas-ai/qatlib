/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedCells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical clique and bridge rows in the five classes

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

/-- On individual amplitudes these are integer neighbor counts. -/
def quotient (m : ℕ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0,(m:ℂ)-2,1,0,0;
     1,(m:ℂ)-3,1,0,0;
     1,(m:ℂ)-2,0,1,0;
     0,0,1,0,(m:ℂ)-1;
     0,0,0,1,(m:ℂ)-2]

/-- Explicit action on per-vertex data at the five colors. -/
def result (m : ℕ) (g : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![((m:ℂ)-2)*g 1+g 2,g 0+((m:ℂ)-3)*g 1+g 2,
    g 0+((m:ℂ)-2)*g 1+g 3,g 2+((m:ℂ)-1)*g 4,g 3+((m:ℂ)-2)*g 4]

/-- Evaluation of each of the five rows. -/
theorem result_eq (m : ℕ) (g : Fin 5 → ℂ) : quotient m *ᵥ g = result m g := by
  funext k
  fin_cases k <;> simp [quotient,mulVec,dotProduct,Fin.sum_univ_succ,result] <;> ring

/-- Exact row formula of the full graph including the bridge. -/
theorem adj_at (j : Fin m) (f : Vertex m → ℂ) (p : Bool) (l : Fin m) :
    (adjacency j *ᵥ f) (p,l) = (∑ a, f (p,a)) - f (p,l) +
      if l = j then f (!p,j) else 0 := by
  have hb := block_action (WithLp.toLp 2 f) p l
  have hc := bridge_action (WithLp.toLp 2 f) p l j
  rw [at_vertex] at hb hc
  change (block m *ᵥ f) (p,l) = ∑ a, f (p,a) at hb
  change (bridge j *ᵥ f) (p,l) = if l = j then f (!p,j) else 0 at hc
  rw [adjacency,add_mulVec,sub_mulVec,one_mulVec,Pi.add_apply,Pi.sub_apply,hb,hc]

/-- The five-dimensional subspace is invariant for the exact adjacency. -/
theorem restrict (hi : i ≠ j) (g : Fin 5 → ℂ) :
    adjacency j *ᵥ pull j i g = pull j i (quotient m *ᵥ g) := by
  rw [result_eq]
  funext ⟨p,l⟩
  rw [adj_at,pull]
  cases p
  · rw [show (∑ a, pull j i g (false,a)) = _ from marked_sum hi g]
    by_cases h : l = j
    · subst l
      simp [pull,cell,hi.symm,result]
      ring
    by_cases h' : l = i
    · subst l
      simp [pull,cell,hi,result]
      ring
    simp [pull,cell,h,h',result]
    ring
  · rw [show (∑ a, pull j i g (true,a)) = _ from other_sum j i g]
    by_cases h : l = j
    · subst l
      simp [pull,cell,hi.symm,result]
      ring
    simp [pull,cell,h,result]
    ring

/-- The marking projection on class a coincides with the physical
single-vertex oracle. -/
theorem restrict_mark (j i : Fin m) (g : Fin 5 → ℂ) :
    mark (false,i) *ᵥ pull j i g = pull j i (mark 0 *ᵥ g) := by
  funext v
  rw [pull,mark,mark,mulVec_diagonal,mulVec_diagonal]
  by_cases h : v = (false,i)
  · subst v
    simp [pull,cell]
  simp [h,red]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
