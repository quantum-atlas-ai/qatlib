/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.AlmostAll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting low levels for a rank-two perturbation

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

omit [DecidableEq V] in
/-- Real part of the overlap with a projected component. -/
theorem projected_form (s x : EuclideanSpace ℂ V) :
    (⟪x,⟪s,x⟫_ℂ • s⟫_ℂ).re = ‖⟪s,x⟫_ℂ‖^2 := by
  rw [inner_smul_right,← inner_conj_symm x s,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The unit eigenstate has a large component in the two distinguished
rays if its energy in the shifted frame is small. -/
theorem band_weight (hx : ‖x‖ = 1) (he : op (pairFrame H s w) x = (a:ℂ) • x)
    (hb : ‖op H x‖ ≤ 1/8) (ha : a ≤ 1/8) :
    3/4 ≤ ‖⟪s,x⟫_ℂ‖^2 + ‖⟪w,x⟫_ℂ‖^2 := by
  have ht := congrArg (fun v => (⟪x,v⟫_ℂ).re) he
  simp only [pair_apply,inner_sub_right,Complex.sub_re,projected_form] at ht
  simp only [inner_smul_right,
    unit_inner hx,mul_one,Complex.one_re,Complex.ofReal_re] at ht
  have hv := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (op H x))
  rw [hx,one_mul] at hv
  linarith

omit [DecidableEq V] in
/-- The total squared weight available to all orthonormal modes is two. -/
theorem weights_total (e : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) :
    ∑ i, (‖⟪s,e i⟫_ℂ‖^2 + ‖⟪w,e i⟫_ℂ‖^2) = 2 := by
  rw [Finset.sum_add_distrib,e.sum_sq_norm_inner_left,e.sum_sq_norm_inner_left,hs,hw]
  norm_num

/-- There are at most two eigenvalues below the cutoff, counted with
multiplicity, in the full vertex space. -/
theorem band_card (hs : ‖s‖ = 1) (hw : ‖w‖ = 1)
    (hb : ∀ x, ‖op H x‖ ≤ (1/8)*‖x‖)
    (hh : (pairFrame H s w).IsHermitian) :
    (Finset.univ.filter (fun i => hh.eigenvalues i ≤ 1/8)).card ≤ 2 := by
  let e := hh.eigenvectorBasis
  let F := Finset.univ.filter (fun i => hh.eigenvalues i ≤ 1/8)
  let g : V → ℝ := fun i => ‖⟪s,e i⟫_ℂ‖^2 + ‖⟪w,e i⟫_ℂ‖^2
  have hu : ∀ i ∈ F, 3/4 ≤ g i := by
    intro i hi
    have hn := e.orthonormal.norm_eq_one i
    apply band_weight hn (basis_level hh i) _ (Finset.mem_filter.mp hi).2
    simpa only [hn,mul_one] using hb (e i)
  have hv := Finset.sum_le_sum hu
  have ht : ∑ i ∈ F, g i ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun i _ _ => show 0 ≤ g i by unfold g; positivity)).trans_eq (weights_total e hs hw)
  rw [Finset.sum_const,nsmul_eq_mul] at hv
  change F.card ≤ 2
  by_contra! he
  have : (3:ℝ) ≤ F.card := by exact_mod_cast he
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
