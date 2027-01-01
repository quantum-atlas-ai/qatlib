/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact inversion of the commutator on crossing blocks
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


/-- Applying the inverse to the commutator recovers
precisely the off-diagonal blocks of X. -/
theorem Sample.left_inverse (h : Sample U P R a g) (X : Matrix (Fin D) (Fin D) ℂ) :
    inverseComm P R (pfComm U X) = crossing P X := by
  obtain ⟨_,_,_,_,hap,hpa,_,_,hra,har⟩ := h
  rw [← center_comm U X a]
  generalize center U a = A at *
  have h₁ : R*pfComm A X*P = (1-P)*X*P := by
    rw [pfComm,mul_sub,sub_mul,← Matrix.mul_assoc R A,hra,
      Matrix.mul_assoc R (X*A),Matrix.mul_assoc X A,hap,mul_zero,mul_zero,sub_zero]
  have h₂ : P*pfComm A X*R = -(P*X*(1-P)) := by
    rw [pfComm,mul_sub,sub_mul,← Matrix.mul_assoc P A,hpa,zero_mul,zero_mul,
      ← Matrix.mul_assoc P X A,Matrix.mul_assoc (P*X) A,har,zero_sub]
  rw [inverseComm,h₁,h₂,sub_neg_eq_add,crossing]

/-- Taking the commutator after applying the inverse also
recovers both crossing terms. -/
theorem Sample.right_inverse (h : Sample U P R a g) (X : Matrix (Fin D) (Fin D) ℂ) :
    pfComm U (inverseComm P R X) = crossing P X := by
  obtain ⟨_,_,_,_,hap,hpa,_,_,hra,har⟩ := h
  rw [← center_comm U _ a]
  generalize center U a = A at *
  have h₁ : A*(R*X*P) = (1-P)*X*P := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,har]
  have h₂ : A*(P*X*R) = 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hap,zero_mul,zero_mul]
  rw [pfComm,inverseComm,mul_sub,sub_mul,h₁,h₂,sub_zero,Matrix.mul_assoc (R*X) P A,
    hpa,mul_zero,Matrix.mul_assoc (P*X) R A,hra,zero_sub,sub_neg_eq_add,crossing]

/-- The norm of the crossing terms is controlled by the
norm of the commutator with the actual sampled unitary. -/
theorem Sample.crossing_bound (h : Sample U P R a g) (hc : ‖pfComm U X‖ ≤ x) :
    ‖crossing P X‖ ≤ 2*x/g := by
  rw [← h.left_inverse]
  exact h.inverse_bound hc

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
