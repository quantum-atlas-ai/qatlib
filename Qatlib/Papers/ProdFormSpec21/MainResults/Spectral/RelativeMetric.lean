/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SignedCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the state-specific projector distance from the relative unitary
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
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- For any two unitaries the distance in (29) is the commutator
norm of the relative unitary and the initial projection. -/
theorem relative_metric (hu : U ∈ unitaryGroup (Fin D) ℂ)
    (hv : V ∈ unitaryGroup (Fin D) ℂ) (P : Matrix (Fin D) (Fin D) ℂ) :
    totalTrotterError U V P = ‖pfComm (Uᴴ*V) P‖ := by
  have hi : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have hj : Vᴴ*V = 1 := mem_unitaryGroup_iff'.mp hv
  have he : (V*P*Vᴴ-U*P*Uᴴ)*V = U*pfComm (Uᴴ*V) P := by
    rw [sub_mul,Matrix.mul_assoc (V*P),hj,mul_one,Matrix.mul_assoc (U*P),
      pfComm,mul_sub,← Matrix.mul_assoc U (Uᴴ*V),← Matrix.mul_assoc U Uᴴ,
      hi,one_mul,← Matrix.mul_assoc U P]
  rw [totalTrotterError,norm_sub_rev,← CStarRing.norm_mul_mem_unitary _ hv,
    he,CStarRing.norm_mem_unitary_mul _ hu]

/-- A signed expansion of the relative unitary translates to a
two-sided estimate of the true state-specific Trotter error. -/
theorem relative_metric_error (hu : U ∈ unitaryGroup (Fin D) ℂ)
    (hv : V ∈ unitaryGroup (Fin D) ℂ) (hp : ‖P‖ ≤ 1) (hq : 0 ≤ q)
    (he : ‖Uᴴ*V - 1 + q•X‖ ≤ ε) :
    |totalTrotterError U V P - q*‖pfComm X P‖| ≤ 2*ε := by
  have hi : pfComm (Uᴴ*V) P - -(q•pfComm X P) = pfComm (Uᴴ*V - 1 + q•X) P := by
    unfold pfComm
    rw [sub_neg_eq_add,smul_sub,add_mul,sub_mul,one_mul,Matrix.smul_mul,
      mul_add,mul_sub,mul_one,Matrix.mul_smul]
    abel
  have hh := abs_norm_sub_norm_le (pfComm (Uᴴ*V) P) (-(q•pfComm X P))
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hq,hi] at hh
  rw [relative_metric hu hv]
  exact hh.trans ((comm_bound he hp).trans_eq (by rw [mul_one]))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
