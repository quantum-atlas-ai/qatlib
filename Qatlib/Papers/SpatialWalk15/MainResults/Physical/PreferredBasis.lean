/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TransitiveRate
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HermitianTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An eigenbasis with the prescribed top vector and its actual phase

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


/-- Global unit phase as a linear isometry. -/
def rotor (V : Type) [Fintype V] (α : ℂ) (ha : ‖α‖ = 1) :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V where
  toFun x := α • x
  invFun x := α⁻¹ • x
  left_inv x := inv_smul_smul₀ (show α ≠ 0 by intro h; simp [h] at ha) x
  right_inv x := smul_inv_smul₀ (show α ≠ 0 by intro h; simp [h] at ha) x
  map_add' x y := smul_add _ _ _
  map_smul' z x := smul_comm α z x
  norm_map' x := by
    change ‖α • x‖ = ‖x‖
    rw [norm_smul,ha,one_mul]

omit [DecidableEq V] in
/-- At least one basis vector has nonzero overlap with a unit state. -/
theorem basis_overlap (e : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (hs : ‖s‖ = 1) :
    ∃ i, ⟪s,e i⟫_ℂ ≠ 0 := by
  by_contra! hn
  have ht := e.sum_sq_norm_inner_right s
  have hu (i : V) : ⟪e i,s⟫_ℂ = 0 := by
    rw [← inner_conj_symm,hn,starRingEnd_apply,star_zero]
  simp [hu,hs] at ht

/-- Two eigenvectors with nonzero overlap have the same energy. -/
theorem overlap_equal (hh : H.IsHermitian)
    (hs : op H s = (a:ℂ) • s) (hx : op H x = (b:ℂ) • x)
    (he : ⟪s,x⟫_ℂ ≠ 0) : a = b := by
  have ht := test_hermitian hh x s
  rw [hs,hx,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at ht
  exact Complex.ofReal_injective (mul_right_cancel₀ he ht)

/-- Orient a full eigenbasis at a prescribed simple eigenstate.
The test excludes any second direction in its eigenspace. -/
theorem preferred_basis (hh : H.IsHermitian) (hs : ‖s‖ = 1)
    (ht : op H s = (a:ℂ) • s)
    (hu : ∀ x : EuclideanSpace ℂ V, ⟪s,x⟫_ℂ = 0 → op H x = (a:ℂ) • x → x = 0) :
    ∃ (e : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (i : V) (E : V → ℝ),
      e i = s ∧ (∀ j, op H (e j) = (E j:ℂ) • e j) ∧ E i = a := by
  let e := hh.eigenvectorBasis
  obtain ⟨i,hi⟩ := basis_overlap e hs
  have hE := overlap_equal hh ht (basis_level hh i) hi
  have he : op H (e i) = (a:ℂ) • e i := by rw [hE]; exact basis_level hh i
  let α := ⟪s,e i⟫_ℂ
  have hv : e i = α • s := by
    apply sub_eq_zero.mp
    apply hu
    · rw [inner_sub_right,inner_smul_right,unit_inner hs,mul_one]
      exact sub_self _
    rw [map_sub,map_smul,he,ht,smul_sub,smul_comm α]
  have hr := e.orthonormal.norm_eq_one i
  rw [hv,norm_smul,hs,mul_one] at hr
  let U := rotor V α⁻¹ (by rw [norm_inv,hr,inv_one])
  have hU (j : V) : e.map U j = α⁻¹ • e j := by rw [OrthonormalBasis.map_apply]; rfl
  refine ⟨e.map U,i,hh.eigenvalues,?_,?_,hE.symm⟩
  · rw [hU,hv,inv_smul_smul₀ hi]
  intro j
  have hj : op H (e j) = (hh.eigenvalues j:ℂ) • e j := basis_level hh j
  rw [hU,map_smul,hj,smul_comm]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
