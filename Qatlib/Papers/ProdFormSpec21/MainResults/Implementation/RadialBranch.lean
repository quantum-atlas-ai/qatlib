/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialPrimitive
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification with the principal skew generator

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- The logarithm is zero at the identity. -/
theorem at_identity : logarithm (1 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
  simp [logarithm,integrand]

/-- Along an exponential the two orders of the differentiated generator agree. -/
theorem linear_path (F : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    HasDerivAt (HamiltonianEvolution F) (HamiltonianEvolution F s * rotate F) s ∧
      HamiltonianEvolution F s * rotate F = rotate F * HamiltonianEvolution F s := by
  have hr : HasDerivAt (HamiltonianEvolution F) (HamiltonianEvolution F s * rotate F) s := by
    simpa only [rotate,Matrix.mul_smul] using generator_right F s
  refine ⟨hr,hr.unique ?_⟩
  simpa only [rotate,Matrix.smul_mul] using generator_derivative F s

/-- On the part of the exponential curve in the unit ball the logarithm has constant slope. -/
theorem log_slope (F : Matrix (Fin D) (Fin D) ℂ)
    (hn : ‖HamiltonianEvolution F s - 1‖ < 1) :
    HasDerivAt (fun x => logarithm (HamiltonianEvolution F x)) (rotate F) s := by
  have he := logarithm_rule (f:=HamiltonianEvolution F)
    (g:=fun x => HamiltonianEvolution F x * rotate F)
    (Eventually.of_forall fun x => ⟨(linear_path F x).1,
      (linear_path F x).1.continuousAt.mul continuousAt_const⟩) hn
  rwa [commute_value hn (linear_path F s).2] at he

/-- No differentiability of eigenvectors or choice of their phases is involved. -/
theorem log_curve (hf : F.IsHermitian) (ht : 0 < t) (hs : t*‖F‖ < 1) :
    logarithm (HamiltonianEvolution F t) = t • rotate F := by
  have hd : ∀ x ∈ uIcc (0:ℝ) t,
      HasDerivAt (fun y => logarithm (HamiltonianEvolution F y)) (rotate F) x := by
    rw [uIcc_of_le ht.le]
    intro x hx
    apply log_slope
    exact (identity_distance hf hx.1).trans_lt
      ((mul_le_mul_of_nonneg_right hx.2 (norm_nonneg F)).trans_lt hs)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f':=fun _ => rotate F) hd (intervalIntegrable_const)
  simpa only [intervalIntegral.integral_const,sub_zero,hamiltonianEvolution_zero,at_identity]
    using h.symm

/-- The principal Hamiltonian specified by its unitary and spectral angles agrees with
the integral logarithm throughout the open one-quarter neighbourhood. -/
theorem identifies (he : Effective W F t) (ht : 0 < t) (hw : ‖W-1‖ < 1/4) :
    logarithm W = t • rotate F := by
  have hb : t*‖F‖ < 1 := by linarith only [(le_div_iff₀ ht).mp (he.norm_le ht),hw]
  rw [← he.2.1]
  exact log_curve he.1 ht hb

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
