/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized five-dimensional adjacency and oracle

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

/-- The normalized five-row adjacency from the supplement, with
x=√(M−2), y=√(M−1) for M=N/2. -/
def printed (m : ℕ) (x y : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0,x,1,0,0;
     x,(m:ℂ)-3,x,0,0;
     1,x,0,1,0;
     0,0,1,0,y;
     0,0,0,y,(m:ℂ)-2]

/-- The exact five-row adjacency at the physical clique size m. -/
def five (m : ℕ) := printed m (Real.sqrt ((m:ℝ)-2)) (Real.sqrt ((m:ℝ)-1))

/-- From class amplitudes per vertex to normalized class amplitudes. -/
def change (m : ℕ) : Matrix (Fin 5) (Fin 5) ℂ :=
  diagonal (fun k => (Real.sqrt (sizes m k):ℂ))

/-- Inverse of the change on a graph with a nonempty blue group. -/
def unscale (m : ℕ) : Matrix (Fin 5) (Fin 5) ℂ :=
  diagonal (fun k => (Real.sqrt (sizes m k):ℂ)⁻¹)

/-- Both orders of the inverse identity. -/
theorem inverse (hm : 3 ≤ m) : unscale m * change m = 1 ∧ change m * unscale m = 1 := by
  constructor
  · rw [unscale,change,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext k
    have hp := sizes_pos hm k
    exact inv_mul_cancel₀ (by positivity)
  · rw [change,unscale,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext k
    have hp := sizes_pos hm k
    exact mul_inv_cancel₀ (by positivity)

/-- Exact similarity with the neighbor-count matrix. -/
theorem rescaled (hm : 3 ≤ m) : five m * change m = change m * quotient m := by
  have hn : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (Real.sqrt ((m:ℝ)-1):ℂ)^2 = (m:ℂ)-1 :=
    by exact_mod_cast Real.sq_sqrt (show 0 ≤ (m:ℝ)-1 by linarith)
  have h₂ : (Real.sqrt ((m:ℝ)-2):ℂ)^2 = (m:ℂ)-2 :=
    by exact_mod_cast Real.sq_sqrt (show 0 ≤ (m:ℝ)-2 by linarith)
  ext i j
  rw [change,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [five,printed,sizes,quotient]
  all_goals first | rw [← sq,h₁] | rw [← sq,h₂] | ring

/-- The change of normalization also commutes with the mark. -/
theorem scale_mark (m : ℕ) : mark 0 * unscale m = unscale m * mark 0 := by
  rw [mark,unscale,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

/-- Physical coordinates of the class embedding. -/
theorem embed_coord (j i : Fin m) (g : EuclideanSpace ℂ (Fin 5)) :
    (embed j i g).ofLp = pull j i (unscale m *ᵥ g.ofLp) := by
  funext v
  rw [pull,unscale,mulVec_diagonal]
  rfl

/-- The exact normalized driver acts on the actual physical class subspace. -/
theorem intertwine (hm : 3 ≤ m) (hi : i ≠ j) (g : EuclideanSpace ℂ (Fin 5)) :
    op (adjacency j) (embed j i g) = embed j i (op (five m) g) := by
  have he : quotient m * unscale m = unscale m * five m := by
    calc
      _ = unscale m * (change m * quotient m) * unscale m := by
        rw [← Matrix.mul_assoc,(inverse hm).1,Matrix.one_mul]
      _ = _ := by rw [← rescaled hm,Matrix.mul_assoc,Matrix.mul_assoc,(inverse hm).2,Matrix.mul_one]
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM,embed_coord,embed_coord,Matrix.ofLp_toEuclideanCLM,restrict hi,
    mulVec_mulVec,mulVec_mulVec,he]

/-- The same embedding intertwines the rank-one marking projectors. -/
theorem oracle_intertwine (j i : Fin m) (g : EuclideanSpace ℂ (Fin 5)) :
    op (mark (false,i)) (embed j i g) = embed j i (op (mark 0) g) := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM,embed_coord,embed_coord,Matrix.ofLp_toEuclideanCLM,restrict_mark,
    mulVec_mulVec,mulVec_mulVec,scale_mark]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
