/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.GramEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing the energies at two different hidden vertices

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
variable {Y : V → EuclideanSpace ℂ V}

/-- Difference identity with a common driver and two different
rank-one marked terms. -/
theorem mode_difference (hh : H.IsHermitian) (i j : V) (a b : ℝ)
    (x y : EuclideanSpace ℂ V) :
    ((a-b:ℝ):ℂ)*⟪x,y⟫_ℂ =
      (⟪x,op (shifted (H-mark j) b) y⟫_ℂ - ⟪op (shifted (H-mark i) a) x,y⟫_ℂ) +
      (⟪x,op (mark j) y⟫_ℂ - ⟪op (mark i) x,y⟫_ℂ) := by
  rw [shifted_eval,shifted_eval,map_sub,map_sub,_root_.sub_apply,_root_.sub_apply,
    inner_sub_right,inner_sub_left,inner_sub_right,inner_sub_left,
    inner_smul_right,inner_smul_left,Complex.conj_ofReal,test_hermitian hh,Complex.ofReal_sub]
  ring

/-- A cross term with a marked projector loses only the coordinate
of the other vector. -/
theorem mark_cross (hy : ‖y‖ ≤ 1) (x : EuclideanSpace ℂ V) (j : V) :
    ‖⟪x,op (mark j) y⟫_ℂ‖ ≤ ‖x j‖ := by
  have hb := (PiLp.norm_apply_le y j).trans hy
  rw [mark_value,inner_smul_right,← inner_conj_symm x (ket j),read_ket,norm_mul,
    Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) hb

/-- Separated local energies force small overlap except at the two
distinguished coordinates. -/
theorem mode_product (hh : H.IsHermitian) (hx : Mode (H-mark i) a σ x)
    (hy : Mode (H-mark j) b σ y) :
    |a-b| * ‖⟪x,y⟫_ℂ‖ ≤ (2*σ + ‖x j‖ + ‖y i‖) := by
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) x (op (shifted (H-mark j) b) y)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hx.1).trans hy.2)
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (op (shifted (H-mark i) a) x) y).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy.1).trans hx.2)
  have h₃ : ‖⟪op (mark i) x,y⟫_ℂ‖ ≤ ‖y i‖ := by
    rw [← inner_conj_symm,Complex.norm_conj]
    exact mark_cross hx.1 _ _
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,mode_difference hh i j]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    ((norm_sub_le _ _).trans (add_le_add (mark_cross hy.1 _ _) h₃))).trans_eq (by ring))

/-- One inequality controls close and distant pairs, with no division
at a repeated energy. -/
theorem charged_product (hh : H.IsHermitian) (hx : Mode (H-mark i) a σ x)
    (hy : Mode (H-mark j) b σ y) (hd : 0 ≤ Δ) :
    Δ * ‖⟪x,y⟫_ℂ‖ ≤
      (if |a-b| ≤ Δ then Δ else 0) + 2*σ + ‖x j‖ + ‖y i‖ := by
  split
  · have hr := (norm_nonneg _).trans hx.2
    have hv : ‖⟪x,y⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hx.1).trans hy.1)
    linarith [mul_le_of_le_one_right hd hv,norm_nonneg (x j),norm_nonneg (y i)]
  rename_i he
  rw [zero_add]
  exact (mul_le_mul_of_nonneg_right (le_of_not_ge he) (norm_nonneg _)).trans
    (mode_product hh hx hy)

omit [DecidableEq V] in
/-- Sum of absolute coordinates on a subset for a subunit state. -/
theorem coordinates_le (hx : ‖x‖ ≤ 1) (S : Finset V)
    (hm : 0 ≤ M) (hn : (Fintype.card V:ℝ) ≤ M^2) :
    ∑ j ∈ S, ‖x j‖ ≤ M := by
  have hs : (∑ j ∈ S, ‖x j‖)^2 ≤ S.card * ∑ j ∈ S, ‖x j‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun j => ‖x j‖)
  have hu : ∑ j ∈ S, ‖x j‖^2 ≤ 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [← EuclideanSpace.norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) hx
  apply (sq_le_sq₀ (by positivity) hm).mp
  exact hs.trans ((mul_le_of_le_one_right (by positivity) hu).trans
    ((Nat.cast_le.mpr (Finset.card_le_univ S)).trans hn))

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
