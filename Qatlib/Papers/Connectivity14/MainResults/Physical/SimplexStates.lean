/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform, row and column amplitudes on all ordered pairs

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

/-- The physical uniform input on all M(M+1) vertices. -/
def start (m : ℕ) : Vec m :=
  WithLp.toLp 2 fun _ => (ρ (m*(m+1)):ℂ)

/-- Constant amplitude 1/M. This auxiliary state will only be used
with a separate norm error bound relative to the initial state. -/
def flat (m : ℕ) : Vec m := WithLp.toLp 2 fun _ => (ρ m:ℂ)^2

/-- Uniform superposition in one clique, including all its vertices. -/
def club (i : Label m) : Vec m :=
  WithLp.toLp 2 fun v => if v.1 = i then (ρ m:ℂ) else 0

/-- Uniform superposition over vertices pointing to one clique. -/
def column (i : Label m) : Vec m :=
  WithLp.toLp 2 fun v => if v.2.val = i then (ρ m:ℂ) else 0

/-- Initial amplitude. -/
theorem start_at (v : Vertex m) : start m v = ρ (m*(m+1)) := rfl

/-- Auxiliary constant amplitude. -/
theorem flat_at (v : Vertex m) : flat m v = (ρ m:ℂ)^2 := rfl

/-- Clique membership selects the nonzero row entries. -/
theorem club_at (i : Label m) (v : Vertex m) :
    club i v = if v.1 = i then (ρ m:ℂ) else 0 := rfl

/-- Second-label membership selects a column. -/
theorem column_at (i : Label m) (v : Vertex m) :
    column i v = if v.2.val = i then (ρ m:ℂ) else 0 := rfl

/-- The initial state has norm one. -/
theorem start_norm (hm : 0 < m) : ‖start m‖ = 1 := by
  have hp : 0 < m*(m+1) := by positivity
  have he : ‖start m‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [start_at,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hp),
      Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
    exact rho_square hp
  nlinarith only [he,norm_nonneg (start m)]

/-- Normalization of each clique superposition. -/
theorem club_norm (hm : 0 < m) (i : Label m) : ‖club i‖ = 1 := by
  have he : ‖club i‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp only [club_at,ite_true,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hm),
        Finset.sum_const,Finset.card_univ,arms,nsmul_eq_mul]
      exact rho_square hm
    · intro j _ hj
      simp [club_at,hj]
    · simp
  nlinarith only [he,norm_nonneg (club i)]

/-- Reversal preserves the coordinate norm and exchanges rows and columns. -/
theorem column_norm (hm : 0 < m) (i : Label m) : ‖column i‖ = 1 := by
  have he : ‖column i‖^2 = ‖club i‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (reversal m) (fun v => ‖club i v‖^2)
  rw [club_norm hm] at he
  nlinarith only [he,norm_nonneg (column i)]

/-- The auxiliary starting vector has squared norm 1+1/M. -/
theorem flat_norm (hm : 0 < m) : ‖flat m‖^2 = 1+(ρ m)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [flat_at,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hm),
    Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linear_combination (((m:ℝ)+1)*(ρ m)^2 + 1) * rho_square hm

/-- A uniform upper bound on the auxiliary norm. -/
theorem flat_le (hm : 0 < m) : ‖flat m‖ ≤ 2 := by
  nlinarith [flat_norm hm,rho_pos hm,rho_le hm]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
