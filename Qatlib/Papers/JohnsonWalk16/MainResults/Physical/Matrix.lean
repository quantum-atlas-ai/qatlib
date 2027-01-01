/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Embedding
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact intersection array and the direction of the normalization ratio

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Layers

variable {n k : ℕ} {v w : JohnsonVertex n k} {i j : Fin (k+1)}

/-- The action of the unnormalized shell matrix on a point column.
These are the incoming, same-shell and outgoing intersection numbers. -/
def entries (n k : ℕ) (i j : Fin (k+1)) : ℝ :=
  (i.val:ℝ)^2 * (if i.val-1 = j.val then 1 else 0) +
  i.val*((n:ℝ)-2*i.val) * (if i.val = j.val then 1 else 0) +
  ((k:ℝ)-i.val)*(n-k-(i.val:ℝ)) * (if i.val+1 = j.val then 1 else 0)

/-- The true number of neighbors of vertex v in shell j. -/
theorem row_count (hn : 2*k ≤ n) (v w : JohnsonVertex n k) (j : Fin (k+1)) :
    radial v w (fun d => if d = j.val then 1 else 0) = entries n k (cell w v) j := by
  rw [row hn]
  rfl

/-- Multiplicity normalization takes the square root of row size divided by
column size. This is the corrected direction of the ratio in Section 2.1. -/
def coeff (w : JohnsonVertex n k) (i j : Fin (k+1)) :=
  entries n k i j * Real.sqrt (size w i) / Real.sqrt (size w j)

/-- The full compression on all the nonempty layers. -/
def reduced (w : JohnsonVertex n k) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Matrix.of fun i j => (coeff w i j:ℂ)

/-- A basis input reads out the corresponding matrix column. -/
theorem point {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (i j : ι) :
    op B (ket j) i = B i j := by
  rw [at_vertex,mulVec,dotProduct]
  simp [ket_at,mul_ite]

/-- Exact adjacency action on an individual normalized shell. -/
theorem on_column (hn : 2*k ≤ n) (w : JohnsonVertex n k) (j : Fin (k+1)) :
    op (links n k) (lift w (ket j)) = lift w (op (reduced w) (ket j)) := by
  ext v
  rw [column,act,apply_lift,point]
  let i := cell w v
  have hp := positive hn w i
  have he : radial v w (fun d => if d = j.val then (Real.sqrt (size w j))⁻¹ else 0) =
      entries n k i j * (Real.sqrt (size w j))⁻¹ := by
    rw [← row_count hn v w, radial,radial,Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [he]
  change _ = (Real.sqrt (size w i):ℂ)⁻¹ * (coeff w i j:ℂ)
  rw [coeff,div_eq_mul_inv]
  push_cast
  have h : (Real.sqrt (size w i):ℂ) ≠ 0 := by positivity
  rw [← mul_assoc,mul_left_comm _ (entries n k i j:ℂ),inv_mul_cancel₀ h,mul_one]

/-- Complex coordinates are the coefficients in the computational basis. -/
theorem resolve (x : EuclideanSpace ℂ (Fin (k+1))) :
    x = ∑ j : Fin (k+1), x j • ket j := by
  ext i
  simp [ket_at,mul_ite]

/-- Exact invariant action of the symmetric compression at every size. -/
theorem intertwines (hn : 2*k ≤ n) (w : JohnsonVertex n k)
    (x : EuclideanSpace ℂ (Fin (k+1))) :
    op (links n k) (lift w x) = lift w (op (reduced w) x) := by
  rw [resolve x]
  simp only [map_sum,map_smul,on_column hn w]

/-- The quotient of a symmetric graph by normalized indicator columns is symmetric. -/
theorem symmetric (hn : 2*k ≤ n) (w : JohnsonVertex n k) (i j : Fin (k+1)) :
    coeff w i j = coeff w j i := by
  let e : EuclideanSpace ℂ (Fin (k+1)) →ₗᵢ[ℂ] Vec n k :=
    { (lift w).toLinearMap with norm_map' := norm_lift hn w }
  have h := test_hermitian (links_hermitian n k) (lift w (ket i)) (lift w (ket j))
  rw [on_column hn w,on_column hn w] at h
  have h₁ (u v : EuclideanSpace ℂ (Fin (k+1))) :
      ⟪lift w u,lift w v⟫_ℂ = ⟪u,v⟫_ℂ := e.inner_map_map u v
  have h₂ (u : EuclideanSpace ℂ (Fin (k+1))) (l : Fin (k+1)) :
      ⟪ket l,u⟫_ℂ = u l := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp [ket_at,mul_ite]
  rw [h₁,h₁,← inner_conj_symm,h₂,h₂,point,point] at h
  simpa [reduced] using h

end Layers

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
