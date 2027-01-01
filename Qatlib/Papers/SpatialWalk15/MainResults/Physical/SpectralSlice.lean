/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OracleIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy slices of a marked state

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral
variable {E f : V → ℝ} {S D : Finset V}


/-- The spectral probability weights of a vector in the actual
eigenbasis. Equal eigenvalues are kept with multiplicity. -/
def weights (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) (i : V) :=
  ‖⟪hh.eigenvectorBasis i,x⟫_ℂ‖^2

/-- The vector obtained by projecting to selected eigenbasis indices. -/
def slice (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) (S : Finset V) :=
  ∑ j ∈ S, ⟪hh.eigenvectorBasis j,x⟫_ℂ • hh.eigenvectorBasis j

/-- The projection to all levels is the original vector. -/
theorem slice_all (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) :
    slice hh x Finset.univ = x := by
  simpa only [slice,OrthonormalBasis.repr_apply_apply] using hh.eigenvectorBasis.sum_repr x

/-- Energy coordinates before and after projection. -/
theorem slice_coordinate (hh : H.IsHermitian) (x : EuclideanSpace ℂ V)
    (S : Finset V) (i : V) :
    ⟪hh.eigenvectorBasis i,slice hh x S⟫_ℂ =
      if i ∈ S then ⟪hh.eigenvectorBasis i,x⟫_ℂ else 0 := by
  let e := hh.eigenvectorBasis
  rw [slice,inner_sum]
  have he (j : V) : ⟪e i,⟪e j,x⟫_ℂ • e j⟫_ℂ = if i=j then ⟪e j,x⟫_ℂ else 0 := by
    rw [inner_smul_right]
    by_cases hi : i = j
    · subst j
      rw [unit_inner (e.orthonormal.norm_eq_one i),mul_one,ite_eq_left rfl]
    rw [e.orthonormal.inner_eq_zero hi,mul_zero,ite_eq_right hi]
  change ∑ j ∈ S, ⟪e i,⟪e j,x⟫_ℂ • e j⟫_ℂ = _
  simp_rw [he]
  rw [Finset.sum_ite_eq]

/-- Sum of the spectral weights over a slice. -/
theorem slice_norm (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) (S : Finset V) :
    ‖slice hh x S‖^2 = ∑ j ∈ S, weights hh x j := by
  rw [← hh.eigenvectorBasis.sum_sq_norm_inner_right]
  have he (j : V) : ‖⟪hh.eigenvectorBasis j,slice hh x S⟫_ℂ‖^2 =
      if j ∈ S then weights hh x j else 0 := by
    rw [slice_coordinate]
    split
    · rfl
    simp
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- The projected vector has the same inner product with its source
as with itself. -/
theorem slice_source (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) (S : Finset V) :
    ⟪x,slice hh x S⟫_ℂ = ((‖slice hh x S‖^2:ℝ):ℂ) := by
  rw [slice_norm,Complex.ofReal_sum,slice,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right,← inner_conj_symm x (hh.eigenvectorBasis j),Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rfl

/-- Weight in a subset is at most the full mass one. -/
theorem weights_le (hh : H.IsHermitian) (hx : ‖x‖ = 1) (S : Finset V) :
    ∑ j ∈ S, weights hh x j ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => sq_nonneg _)).trans_eq ?_
  rw [hh.eigenvectorBasis.sum_sq_norm_inner_right,hx,one_pow]

/-- Unit-norm inputs have subunit projections. -/
theorem slice_le (hh : H.IsHermitian) (hx : ‖x‖ = 1) (S : Finset V) :
    ‖slice hh x S‖ ≤ 1 := by
  have hu := weights_le hh hx S
  rw [← slice_norm] at hu
  nlinarith

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
