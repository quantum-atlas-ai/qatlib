/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PairedTransfer
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simplicity of high-energy lines after the marked perturbation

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

/-- Effect of a complete rank-one marked perturbation on a
principal row. -/
theorem Principal.test_mark (h : Principal H v a)
    (he : op (-(H+target w)) x = (d:ℂ) • x) :
    ((a:ℂ)+(d:ℂ))*⟪v,x⟫_ℂ = -⟪w,x⟫_ℂ*⟪v,w⟫_ℂ := by
  have hr := congrArg (fun z => ⟪v,z⟫_ℂ) he
  simp only [map_neg,map_add,_root_.neg_apply,_root_.add_apply,apply_target,inner_neg_right,
    inner_add_right,inner_smul_right] at hr
  rw [← test_hermitian h.1 x v,h.2.2.1,inner_smul_left,Complex.conj_ofReal] at hr
  linear_combination -hr

/-- Nonzero marked overlap excludes the old principal energy for an
eigenvector that also reads the marked state. -/
theorem Principal.excluded (h : Principal H v a)
    (he : op (-(H+target w)) x = (d:ℂ) • x)
    (hv : ⟪v,w⟫_ℂ ≠ 0) (hx : ⟪w,x⟫_ℂ ≠ 0) : (a:ℂ)+(d:ℂ) ≠ 0 := by
  intro hz
  have hu := h.test_mark he
  rw [hz,zero_mul] at hu
  exact mul_ne_zero (neg_ne_zero.mpr hx) hv hu.symm

/-- Any marked-orthogonal eigenvector at this energy would have to
belong to the small off-principal spectrum. -/
theorem Aligned.no_dark (h : Aligned H s v a t b) (hd : 5*b < |d|)
    (hz : (a:ℂ)+(d:ℂ) ≠ 0) (he : op (-(H+target w)) y = (d:ℂ) • y)
    (hy : ⟪w,y⟫_ℂ = 0) : y = 0 := by
  have hv := h.2.1.test_mark he
  rw [hy,neg_zero,zero_mul] at hv
  have hk := h.off ((mul_eq_zero.mp hv).resolve_left hz)
  rw [map_neg,map_add,_root_.neg_apply,_root_.add_apply,apply_target,hy,zero_smul,
    add_zero,neg_eq_iff_eq_neg] at he
  rw [he,norm_neg,scale_norm] at hk
  by_contra hf
  exact (not_lt.mpr hk) (mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr hf))

/-- Rank-one perturbation cannot create two orthonormal eigenvectors
at the same high energy with nonzero principal and marked overlaps. -/
theorem Aligned.simple (h : Aligned H s v a t b) (hv : ⟪v,w⟫_ℂ ≠ 0)
    (hx : ⟪w,x⟫_ℂ ≠ 0) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0)
    (he : op (-(H+target w)) x = (d:ℂ) • x)
    (hf : op (-(H+target w)) y = (c:ℂ) • y) (hd : 5*b < |d|) : d ≠ c := by
  rintro rfl
  let z := ⟪w,x⟫_ℂ • y - ⟪w,y⟫_ℂ • x
  have ht : op (-(H+target w)) z = (d:ℂ) • z := by
    unfold z
    rw [map_sub,map_smul,map_smul,he,hf]
    module
  have hu : ⟪w,z⟫_ℂ = 0 := by
    unfold z
    rw [inner_sub_right,inner_smul_right,inner_smul_right,mul_comm,sub_self]
  have hr := h.no_dark hd (h.2.1.excluded he hv hx) ht hu
  have hm : ⟪y,z⟫_ℂ = ⟪w,x⟫_ℂ := by
    unfold z
    rw [inner_sub_right,inner_smul_right,inner_smul_right,unit_inner hy,← inner_conj_symm y x,
      ho,map_zero,mul_zero,mul_one,sub_zero]
  rw [hr,inner_zero_right] at hm
  exact hx hm.symm

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
