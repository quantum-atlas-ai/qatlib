/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TransitiveRate
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BlindInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing an orbit-constant state on an arbitrary common input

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
variable {V : Type} [Fintype V] [DecidableEq V] {u v w i j : V} {G : SimpleGraph V}
variable {n k r m : ℕ} {γ t a b c d ε δ η σ : ℝ}
variable {H : Matrix V V ℂ} {ψ x y s : EuclideanSpace ℂ V}
variable {S : Finset V} {z : EuclideanSpace ℂ V} {w₀ : ℂ}


namespace Orbit

/-- Squared mass of a complex vector in a selected set of coordinates. -/
def portion (S : Finset V) (x : EuclideanSpace ℂ V) := ∑ j ∈ S, ‖x j‖^2

omit [Fintype V] [DecidableEq V] in
/-- Nonnegative squared mass. -/
theorem portion_nonneg (S : Finset V) (x : EuclideanSpace ℂ V) : 0 ≤ portion S x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
/-- A unit state has at most one unit of squared mass in the selected coordinates. -/
theorem portion_unit (hx : ‖x‖ = 1) (S : Finset V) : portion S x ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => sq_nonneg _)).trans_eq ?_
  rw [← EuclideanSpace.norm_sq_eq,hx,one_pow]

omit [DecidableEq V] in
/-- Cauchy–Schwarz restricted to a set of vertices. -/
theorem inner_piece (hz : ‖z‖ = 1) (S : Finset V) (y : EuclideanSpace ℂ V) :
    ‖∑ j ∈ S, y j*star (z j)‖^2 ≤ portion S y := by
  have hn := norm_sum_le S (fun j => y j*star (z j))
  simp only [norm_mul,norm_star] at hn
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun j => ‖y j‖) (fun j => ‖z j‖)).trans
    (mul_le_of_le_one_right (portion_nonneg _ _) (portion_unit hz _))

/-- A square triangle estimate used to combine the two contributions. -/
theorem combine (u v : ℂ) : ‖u+v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    (by nlinarith [sq_nonneg (‖u‖-‖v‖)])

/-- If a state is constant outside S and S occupies at most half
the register, its overlap with a zero-sum input is controlled by S. -/
theorem flat_outside (hz : ‖z‖ = 1) (hs : S.card ≤ (Sᶜ).card)
    (hf : ∀ j ∈ Sᶜ, z j = w₀) (hy : ∑ j, y j = 0) :
    ‖⟪z,y⟫_ℂ‖^2 ≤ 4*portion S y := by
  have hc : (S.card:ℝ)*‖w₀‖^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (sq_nonneg _)).trans ?_
    have hp := portion_unit hz Sᶜ
    rw [portion,Finset.sum_congr rfl (fun j hj => congrArg (fun u : ℂ => ‖u‖^2) (hf j hj)),
      Finset.sum_const,nsmul_eq_mul] at hp
    exact hp
  have ht : ∑ j ∈ Sᶜ, y j*star (z j) = -(∑ j ∈ S, y j)*star w₀ := by
    have hu := Finset.sum_add_sum_compl S (fun j => y j)
    rw [hy] at hu
    have hh : ∑ j ∈ Sᶜ, y j = -(∑ j ∈ S, y j) := eq_neg_of_add_eq_zero_right hu
    rw [← hh,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [hf j hj]
  have he : ‖∑ j ∈ Sᶜ, y j*star (z j)‖^2 ≤ portion S y := by
    rw [ht,norm_mul,norm_neg,norm_star,mul_pow]
    refine (mul_le_mul_of_nonneg_right (row_square (fun j => y j) S) (sq_nonneg _)).trans ?_
    change S.card * portion S y * _ ≤ _
    linarith [mul_le_mul_of_nonneg_right hc (portion_nonneg S y)]
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,← Finset.sum_add_sum_compl S]
  exact (combine _ _).trans (by
    change 2*‖∑ j ∈ S, y j*star (z j)‖^2 + 2*‖∑ j ∈ Sᶜ, y j*star (z j)‖^2 ≤ _
    linarith [inner_piece hz S y])

end Orbit

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
