/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Target
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inversion on the subspace perpendicular to the leading eigenstate

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


/-- A normalized eigenstate at 1, with the rest of the spectrum in
[−c,c]. The norm formulation permits arbitrary multiplicity off the top. -/
def Gap (H : Matrix V V ℂ) (s : EuclideanSpace ℂ V) (c : ℝ) :=
  H.IsHermitian ∧ ‖s‖ = 1 ∧ op H s = s ∧ 0 ≤ c ∧ c < 1 ∧
  ∀ x, ⟪s,x⟫_ℂ = 0 → ‖op H x‖ ≤ c*‖x‖

/-- The operator to invert on the perpendicular space. -/
def loss (H : Matrix V V ℂ) (x : EuclideanSpace ℂ V) := x - op H x

/-- The free matrix is Hermitian. -/
theorem Gap.hermitian (h : Gap H s c) : H.IsHermitian := h.1

/-- Normalization at the top level. -/
theorem Gap.unit (h : Gap H s c) : ‖s‖ = 1 := h.2.1

/-- The starting state lies at eigenvalue one. -/
theorem Gap.top (h : Gap H s c) : op H s = s := h.2.2.1

/-- The nonprincipal spectral radius is bounded strictly below one. -/
theorem Gap.bounds (h : Gap H s c) : 0 ≤ c ∧ c < 1 := ⟨h.2.2.2.1,h.2.2.2.2.1⟩

/-- The contraction away from the principal direction. -/
theorem Gap.off (h : Gap H s c) (hx : ⟪s,x⟫_ℂ = 0) : ‖op H x‖ ≤ c*‖x‖ :=
  h.2.2.2.2.2 x hx

/-- Duality for the free energy difference. -/
theorem dual (hh : H.IsHermitian) (x y : EuclideanSpace ℂ V) :
    ⟪loss H x,y⟫_ℂ = ⟪x,loss H y⟫_ℂ := by
  rw [loss,loss,inner_sub_left,inner_sub_right,test_hermitian hh]

/-- All images are orthogonal to the principal state. -/
theorem Gap.image (h : Gap H s c) (x : EuclideanSpace ℂ V) :
    ⟪s,loss H x⟫_ℂ = 0 := by
  rw [← dual h.hermitian,loss,h.top,sub_self,inner_zero_left]

/-- A finite bound for the inverse on the complementary space. -/
theorem Gap.inverse_bound (h : Gap H s c) (hx : ⟪s,x⟫_ℂ = 0) :
    (1-c)*‖x‖ ≤ ‖loss H x‖ ∧ ‖loss H x‖ ≤ (1+c)*‖x‖ := by
  unfold loss
  constructor <;> linarith [h.off hx,norm_le_norm_sub_add x (op H x),norm_sub_le x (op H x)]

/-- Adding the principal projector removes the unique zero mode. -/
theorem Gap.solve (h : Gap H s c) (hu : ⟪s,u⟫_ℂ = 0) :
    ∃ z, ⟪s,z⟫_ℂ = 0 ∧ loss H z = u := by
  let T : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V :=
    (1 - op H + op (target s) : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V).toLinearMap
  have ht (x : EuclideanSpace ℂ V) : T x = loss H x + ⟪s,x⟫_ℂ • s := by
    rw [← apply_target]
    rfl
  have read (x : EuclideanSpace ℂ V) : ⟪s,T x⟫_ℂ = ⟪s,x⟫_ℂ := by
    rw [ht,inner_add_right,h.image,inner_smul_right,unit_inner h.unit,zero_add,mul_one]
  have hT : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x he
    have hx : ⟪s,x⟫_ℂ = 0 := by rw [← read,he,inner_zero_right]
    rw [ht,hx,zero_smul,add_zero] at he
    have hn := (h.inverse_bound hx).1
    rw [he,norm_zero] at hn
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hn (sub_pos.mpr h.bounds.2))
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hT u
  have hp : ⟪s,z⟫_ℂ = 0 := by rw [← read,hz,hu]
  rw [ht,hp,zero_smul,add_zero] at hz
  exact ⟨z,hp,hz⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
