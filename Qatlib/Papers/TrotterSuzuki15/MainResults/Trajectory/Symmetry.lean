/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Vacuum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symmetric position and momentum on the polynomial number domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


open scoped InnerProductSpace

/-- The inner product of two padded states is their original
finite-dimensional inner product. -/
theorem pad_inner {D : ℕ} (v w : Space (Fin D)) :
    ⟪pad D v,pad D w⟫_ℂ = ⟪v,w⟫_ℂ := by
  let f : Space (Fin D) →ₗᵢ[ℂ] State := ⟨pad D,norm_pad D⟩
  exact f.inner_map_map _ _

/-- The adjoint action of a finite matrix on any pair of vectors
retained by the cutoff. -/
theorem lift_adjoint {D : ℕ} (X : Op D) {v w : State}
    (hv : Low D v) (hw : Low D w) :
    ⟪lift X v,w⟫_ℂ = ⟪v,lift Xᴴ w⟫_ℂ := by
  have he : ⟪onState (cut D v) X,cut D w⟫_ℂ =
      ⟪cut D v,onState (cut D w) Xᴴ⟫_ℂ := by
    rw [onState_eq,onState_eq,← Matrix.star_eq_conjTranspose,map_star]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  calc
    _ = ⟪pad D (onState (cut D v) X),pad D (cut D w)⟫_ℂ := by
      rw [hw.pad_cut le_rfl]; rfl
    _ = ⟪pad D (cut D v),pad D (onState (cut D w) Xᴴ)⟫_ℂ := by
      rw [pad_inner,pad_inner,he]
    _ = _ := by rw [hv.pad_cut le_rfl]; rfl

/-- Symmetry of an unbounded operator when tested on the common
number domain. -/
def Symmetric (X : End) : Prop :=
  ∀ v w : core, ⟪(X v : State),(w : State)⟫_ℂ = ⟪(v : State),(X w : State)⟫_ℂ

/-- A local Hermitian matrix realization is symmetric on the
invariant number domain. -/
theorem local_symmetric {Z : End} {X : Family} (h : ∀ D, (X D)ᴴ = X D)
    (hz : ∀ v : core, ∀ D, level v+1 ≤ D → (Z v : State) = lift (X D) v) :
    Symmetric Z := by
  intro v w
  let D := level v + level w + 1
  rw [hz v D (by unfold D; omega),hz w D (by unfold D; omega),
    lift_adjoint _ ((low_level v).mono (by unfold D; omega))
      ((low_level w).mono (by unfold D; omega)),h D]

/-- The normalized position operator is symmetric. -/
theorem position_symmetric : Symmetric position := by
  refine local_symmetric (X := fun D => (Real.sqrt 2 : ℂ)⁻¹ • plus D) ?_ ?_
  · intro D
    simp [Matrix.conjTranspose_smul,plus,raising,Matrix.conjTranspose_add,add_comm]
  intro v D hd
  rw [position,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Q,
    local_plus.operator_eq v (low_level v) hd,lift_smul]

/-- The normalized momentum operator is symmetric. -/
theorem momentum_symmetric : Symmetric momentum := by
  refine local_symmetric (X := fun D => (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) • minus D) ?_ ?_
  · intro D
    have hm : (minus D)ᴴ = - minus D := by
      rw [minus,raising,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,neg_sub]
    rw [Matrix.conjTranspose_smul,hm]
    simp
  intro v D hd
  rw [momentum,LinearMap.smul_apply,Submodule.coe_smul_of_tower,R,
    local_minus.operator_eq v (low_level v) hd,lift_smul]

/-- All algebraic powers of a symmetric domain operator are symmetric. -/
theorem Symmetric.pow {X : End} (h : Symmetric X) (n : ℕ) : Symmetric (X^n) := by
  induction n with
  | zero => rw [pow_zero]; intro v w; rfl
  | succ n ih =>
    intro v w
    rw [pow_succ',Module.End.mul_apply,h,ih]
    congr 2
    rw [← Module.End.mul_apply,← pow_succ,← pow_succ']

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
