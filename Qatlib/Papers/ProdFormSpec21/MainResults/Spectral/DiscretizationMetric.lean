/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Discretization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of both relative discretization errors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- State-specific projector error is stable under perturbation of
either propagator, with no spectral gap assumption. -/
theorem endpoint_distortion (hu : U ∈ unitaryGroup (Fin D) ℂ)
    (hv : V ∈ unitaryGroup (Fin D) ℂ) (hp : ‖P‖ ≤ 1) (Q : Matrix (Fin D) (Fin D) ℂ) :
    |adiabaticError V P Q - adiabaticError U P Q| ≤ 2*‖U-V‖ := by
  have hh := abs_norm_sub_norm_le (V*P*Vᴴ-Q) (U*P*Uᴴ-Q)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (V*P*Vᴴ) (U*P*Uᴴ)] at hh
  have hi : ‖Uᴴ*V-1‖ ≤ ‖U-V‖ := by
    have he : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
    have hx : Uᴴ ∈ unitaryGroup (Fin D) ℂ := by
      rw [mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose]
      exact mem_unitaryGroup_iff.mp hu
    rw [← he,← mul_sub,CStarRing.norm_mem_unitary_mul _ hx,norm_sub_rev]
  have he : pfComm (Uᴴ*V) P = pfComm (Uᴴ*V-1) P := by
    rw [pfComm,pfComm,sub_mul,one_mul,mul_sub,mul_one]
    abel
  refine hh.trans ?_
  change totalTrotterError U V P ≤ _
  rw [relative_metric hu hv,he]
  exact (comm_bound hi hp).trans_eq (by ring)

/-- For separated endpoint lines the short continuous evolution
has nonvanishing endpoint error. Both denominators in (33)
are therefore bounded away from zero in this example. -/
theorem endpoint_floor (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 ≤ t) (h' : t ≤ 1/256) (hp : ‖P‖ ≤ 1) (hx : 1/2 ≤ ‖P-Q‖) :
    1/4 ≤ adiabaticError (U₁ 1) P Q := by
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hh := (abs_le.mp (endpoint_distortion (hu.unitary h.1 h₁)
    (unitaryGroup (Fin D) ℂ).one_mem hp Q)).2
  rw [show adiabaticError 1 P Q = ‖P-Q‖ by simp [adiabaticError]] at hh
  linarith only [hx,h',hh,short_distance h hu ht]

/-- Each of the two relative errors in (33) is bounded by
the reciprocal of the mesh size, uniformly in the path. -/
theorem relative_discretization (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 ≤ t) (h' : t ≤ 1/256) (hm : 0 < M)
    (hp : ‖P‖ ≤ 1) (hx : 1/2 ≤ ‖P-Q‖) :
    |adiabaticError (sampled K t M) P Q - adiabaticError (U₁ 1) P Q| ≤
      adiabaticError (U₁ 1) P Q / M := by
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hv : sampled K t M ∈ unitaryGroup (Fin D) ℂ :=
    sweep_unitary fun j _ => hamiltonianEvolution_unitary (h.1 _) _
  refine (endpoint_distortion (hu.unitary h.1 h₁) hv hp Q).trans
    ((mul_le_mul_of_nonneg_left (full_discretization h hu ht hm) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [endpoint_floor h hu ht h' hp hx,h'])
    (by positivity)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
