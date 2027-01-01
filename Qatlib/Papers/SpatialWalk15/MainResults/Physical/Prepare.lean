/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ReciprocalBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resolvent associated to a normalized marked vector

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


/-- Part of the marked state perpendicular to the starting direction. -/
def rest (s w : EuclideanSpace ℂ V) (ε : ℝ) := w - (ε:ℂ) • s

/-- Input data for a real nonnegative overlap. The target phase will
be fixed separately. -/
def Prepared (H : Matrix V V ℂ) (s w z : EuclideanSpace ℂ V) (c ε : ℝ) :=
  Gap H s c ∧ ‖w‖ = 1 ∧ ⟪s,w⟫_ℂ = (ε:ℂ) ∧ 0 < ε ∧ ε ≤ 1/2 ∧
  ⟪s,z⟫_ℂ = 0 ∧ loss H z = rest s w ε

/-- Every such input permits a solution of the complementary equation. -/
theorem Gap.prepare (h : Gap H s c) (hw : ‖w‖ = 1) (he : ⟪s,w⟫_ℂ = (ε:ℂ))
    (hp : 0 < ε) (ht : ε ≤ 1/2) : ∃ z, Prepared H s w z c ε := by
  have hu : ⟪s,rest s w ε⟫_ℂ = 0 := by
    rw [rest,inner_sub_right,inner_smul_right,he,unit_inner h.unit,mul_one,sub_self]
  obtain ⟨z,hz,hg⟩ := h.solve hu
  exact ⟨z,h,hw,he,hp,ht,hz,hg⟩

/-- The leading spectral assumption is preserved. -/
theorem Prepared.gap (h : Prepared H s w z c ε) : Gap H s c := h.1

/-- The target is a unit vector. -/
theorem Prepared.unit (h : Prepared H s w z c ε) : ‖w‖ = 1 := h.2.1

/-- The target phase is aligned with the initial state. -/
theorem Prepared.overlap (h : Prepared H s w z c ε) : ⟪s,w⟫_ℂ = (ε:ℂ) := h.2.2.1

/-- The overlap is in the small positive range. -/
theorem Prepared.small (h : Prepared H s w z c ε) : 0 < ε ∧ ε ≤ 1/2 :=
  ⟨h.2.2.2.1,h.2.2.2.2.1⟩

/-- Orthogonality of the complementary solution. -/
theorem Prepared.normal (h : Prepared H s w z c ε) : ⟪s,z⟫_ℂ = 0 := h.2.2.2.2.2.1

/-- The weighted inverse maps back to the off-axis part of the mark. -/
theorem Prepared.image (h : Prepared H s w z c ε) : loss H z = rest s w ε :=
  h.2.2.2.2.2.2

/-- Overlap with the mark is the real energy form. -/
theorem Prepared.energy_inner (h : Prepared H s w z c ε) : ⟪w,z⟫_ℂ = (form H z:ℂ) := by
  have he := form_eq h.gap.hermitian z
  rwa [h.image,rest,inner_sub_left,inner_smul_left,h.normal,mul_zero,sub_zero] at he

/-- The correct mass of all nonprincipal eigenspaces is 1−ε². -/
theorem Prepared.mass (h : Prepared H s w z c ε) : ‖loss H z‖^2 = 1-ε^2 := by
  have hw : ⟪w,s⟫_ℂ = (ε:ℂ) := by rw [← inner_conj_symm,h.overlap,Complex.conj_ofReal]
  rw [h.image,rest,norm_sub_sq (𝕜 := ℂ),inner_smul_right,hw,h.unit,scale_norm,
    h.gap.unit,mul_one,sq_abs]
  change (1:ℝ)^2-2*((ε:ℂ)*ε).re + _ = _
  rw [← Complex.ofReal_mul,Complex.ofReal_re]
  ring

/-- Both inverse and image have positive norm. -/
theorem Prepared.positive (h : Prepared H s w z c ε) :
    0 < ‖loss H z‖ ∧ 0 < ‖z‖ := by
  have hu : 0 < ‖loss H z‖ := by nlinarith [h.mass,h.small.1,h.small.2,norm_nonneg (loss H z)]
  refine ⟨hu,norm_pos_iff.mpr fun he => ?_⟩
  simp [he,loss] at hu

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
