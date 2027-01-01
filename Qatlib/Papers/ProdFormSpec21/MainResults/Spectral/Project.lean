/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Actions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral regions in the source notation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- A spectral projector expressed in the paper's own
rank-one notation for any orthonormal eigenbasis. -/
def region (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (J : Finset ι) :=
  spectralProjector (fun i => (e i).ofLp) J

/-- The spectral region acts by summing the specified
orthonormal components. -/
theorem region_action (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (J : Finset ι) (v : EuclideanSpace ℂ ι) :
    act (region e J) v = ∑ i ∈ J, ⟪e i,v⟫_ℂ • e i := by
  rw [region,spectralProjector,map_sum]
  simp only [_root_.sum_apply,act_rank]

/-- Each basis vector is selected precisely by membership
in the chosen spectral region. -/
theorem region_basis (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (J : Finset ι) (i : ι) :
    act (region e J) (e i) = if i ∈ J then e i else 0 := by
  rw [region_action]
  simp only [e.inner_eq_ite,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq']

/-- Matrices agreeing on every basis vector agree everywhere. -/
theorem matrix_ext (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (h : ∀ i, act A (e i) = act B (e i)) : A = B := by
  apply act.injective
  apply ContinuousLinearMap.ext
  intro v
  change act A v = act B v
  rw [← e.sum_repr' v]
  simp only [map_sum,map_smul,h]

/-- Every spectral region is an orthogonal projector. -/
theorem region_projector (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (J : Finset ι) :
    Projector (region e J) := by
  constructor
  · change (region e J)ᴴ = region e J
    rw [region,spectralProjector,conjTranspose_sum]
    exact Finset.sum_congr rfl (fun i _ => (rank_hermitian _).eq)
  apply matrix_ext e
  intro i
  rw [act_mul,region_basis]
  by_cases hi : i ∈ J <;> simp only [hi,ite_true,ite_false,region_basis,map_zero]

/-- The complementary region is exactly the complementary
matrix, without any rank restriction. -/
theorem region_complement (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (J : Finset ι) :
    region e Jᶜ = 1 - region e J := by
  apply matrix_ext e
  intro i
  rw [region_basis,act_sub,act_one,region_basis]
  by_cases hi : i ∈ J <;> simp [hi]

/-- Overlaps with the chosen basis are retained on the region
and vanish off the region. -/
theorem region_coeff (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (J : Finset ι) (i : ι) (v : EuclideanSpace ℂ ι) :
    ⟪e i,act (region e J) v⟫_ℂ = if i ∈ J then ⟪e i,v⟫_ℂ else 0 := by
  rw [region_action,inner_sum]
  simp only [inner_smul_right,e.inner_eq_ite,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
