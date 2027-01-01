/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Rotation
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Graph
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Restriction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of the cell coordinates to the observed probability

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Cells

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m b : ℕ} {u v w : V} {γ t E : ℝ}

open Qatlib.Foundations.PureStateMath

omit [DecidableEq V] in
/-- Equation (4) is the actual normal Hamiltonian in the existing
three-cell reduction. -/
theorem adjacency (h : G.IsSRGWith n k l m) (hk : 0 < k) (hb : k+1 < n)
    (hm : 0 < m) (γ : ℝ) :
    normalHamiltonian k (n-k-1) l m γ = cx (normal k l m γ) := by
  apply normal_eq hk (by omega) hm
  rw [Nat.cast_sub (by omega : 1 ≤ n-k),Nat.cast_sub (by omega : k ≤ n),Nat.cast_one]
  exact relation h hb hm

/-- The uniform input in normalized cell coordinates. -/
def start3 (n k b : ℕ) := WithLp.toLp 2 (uniformCoeffs n k b)

/-- The marked probability in (4) is exactly the measured weight on the
original vertex set. -/
theorem observed (h : G.IsSRGWith n k l m) (hk : 0 < k) (hb : k+1 < n)
    (hm : 0 < m) (w : V) (γ t : ℝ) :
    success G w γ t = ‖walk (cx (normal k l m γ)) t (start3 n k (n-k-1)) 0‖^2 := by
  rw [success,walk,at_vertex,walk,at_vertex,← adjacency h hk hb hm]
  have hv : (initial V).ofLp = (fun _ : V => (1 : ℂ)/(Real.sqrt n : ℂ)) := by
    funext v
    change initial V v = _
    rw [initial_at h,ρ,Complex.ofReal_inv,one_div]
  rw [hv]
  exact uniform_weight G w h hk (by omega) γ t

/-- The complexification preserves the matrix product. -/
theorem complex_product (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    cx (A*B) = cx A * cx B := by
  ext i j
  simp [cx,Matrix.mul_apply,Complex.ofReal_sum]

/-- The conjugacy in (5) in the direction needed for the walk. -/
theorem change {K B L M : ℝ} (hk : 0 < K) (hb : 0 < B) (hm : 0 < M)
    (he : K*(K-L-1) = B*M) (γ : ℝ) :
    normal K L M γ * rotate K B = rotate K B * rotated K B L M γ := by
  rw [← conjugation hk hb hm he γ,← Matrix.mul_assoc,← Matrix.mul_assoc,
    (orthogonal hk hb).2,rotate,transpose]
  have ho := (orthogonal hk hb).1
  rw [rotate,transpose] at ho
  rw [ho,Matrix.one_mul]

/-- Only the first two directions are occupied at time zero. -/
def input (n k b : ℕ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(1:ℂ)/Real.sqrt n,(Real.sqrt ((k:ℝ)+b):ℂ)/Real.sqrt n,0]

/-- Conversion to the new basis yields exactly the physical input. -/
theorem rotated_input (hk : 0 < k) (hb : 0 < b) (n : ℕ) :
    op (cx (rotate k b)) (input n k b) = start3 n k b := by
  have hz : (Real.sqrt ((k:ℝ)+b):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i
  rw [at_vertex]
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_three,input,start3,uniformCoeffs,
    cellScales,cx,rotate,frame]
  all_goals field_simp

/-- The observed coordinate is unchanged by the rotation. -/
theorem first_row (k b : ℕ) (x : EuclideanSpace ℂ (Fin 3)) :
    op (cx (rotate k b)) x 0 = x 0 := by
  rw [at_vertex]
  simp [cx,rotate,frame,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

/-- Physical transfer of the entire exponentiated conjugation. -/
theorem measured (h : G.IsSRGWith n k l m) (hk : 0 < k) (hb : k+1 < n)
    (hm : 0 < m) (w : V) (γ t : ℝ) :
    success G w γ t =
      ‖walk (cx (rotated k (↑(n-k-1:ℕ)) l m γ)) t (input n k (n-k-1)) 0‖^2 := by
  have hp : 0 < n-k-1 := by omega
  have he : (k:ℝ)*(k-l-1) = ((n-k-1:ℕ):ℝ)*m := by
    rw [Nat.cast_sub (by omega : 1 ≤ n-k),Nat.cast_sub (by omega : k ≤ n),Nat.cast_one]
    exact relation h hb hm
  have hu := congrArg cx (change (by positivity) (by positivity) (by positivity) he γ)
  rw [complex_product,complex_product] at hu
  have hc : ∀ x : EuclideanSpace ℂ (Fin 3),
      op (cx (normal k l m γ)) (op (cx (rotate k (↑(n-k-1:ℕ)))) x) =
      op (cx (rotate k (↑(n-k-1:ℕ)))) (op (cx (rotated k (↑(n-k-1:ℕ)) l m γ)) x) := by
    intro x
    have hv := congrArg (fun A => op A x) hu
    simp only [map_mul] at hv
    exact hv
  rw [observed h hk hb hm,← rotated_input hk hp,restricted_walk hc,first_row]

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
