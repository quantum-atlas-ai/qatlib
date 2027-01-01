/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpectralRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The continuous commutator equation and its endpoint estimate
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


/-- The auxiliary operator that solves the commutator
equation for the derivative of an isolated level. -/
def waveCorrection (P R Y : Matrix (Fin D) (Fin D) ℂ) :=
  P*Y*(R*R)-(R*R)*Y*P

/-- For the actual Hamiltonian H the commutator of the
auxiliary operator is exactly the projection derivative. -/
theorem wave_commutator (h : Complement (center H a) P R g)
    (Y : Matrix (Fin D) (Fin D) ℂ) :
    pfComm H (waveCorrection P R Y) = lineRate P R Y := by
  obtain ⟨_,_,_,hap,hpa,hrp,hpr,hra,har⟩ := h
  rw [← center_comm H _ a]
  generalize center H a = A at *
  have h₁ : A*(R*R) = R := by
    rw [← Matrix.mul_assoc,har,sub_mul,one_mul,hpr,sub_zero]
  have h₂ : (R*R)*A = R := by
    rw [Matrix.mul_assoc,hra,mul_sub,mul_one,hrp,sub_zero]
  have h₃ : A*(P*Y*(R*R)) = 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc A P Y,hap,zero_mul,zero_mul]
  have h₄ : A*((R*R)*Y*P) = R*Y*P := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁]
  rw [waveCorrection,pfComm,mul_sub,h₃,h₄,sub_mul,Matrix.mul_assoc _ (R*R),
    h₂,Matrix.mul_assoc _ P,hpa,mul_zero,sub_zero,lineRate]
  abel

/-- Each endpoint contribution uses two reciprocal powers
of the local gap. -/
theorem wave_bound (h : Complement A P R g) (Y : Matrix (Fin D) (Fin D) ℂ) :
    ‖waveCorrection P R Y‖ ≤ 2*‖Y‖/g^2 := by
  obtain ⟨_,hp,hr,_⟩ := h
  have hs := mul_bound hr hr
  exact (norm_sub_le _ _).trans ((add_le_add (mul_bound (mul_bound hp le_rfl) hs)
    (mul_bound (mul_bound hs le_rfl) hp)).trans_eq (by ring))

/-- Derivative of one ordered three-factor product. -/
def tripleRate (A X B A' X' B' : Matrix (Fin D) (Fin D) ℂ) :=
  (A'*X+A*X')*B+A*X*B'

/-- A bound on the derivative accounting for all three
varying factors in order. -/
theorem triple_rate_bound {A' X' B' : Matrix (Fin D) (Fin D) ℂ}
    {x y z x' y' z' : ℝ} (ha : ‖A‖ ≤ x) (hx : ‖X‖ ≤ y) (hb : ‖B‖ ≤ z)
    (ha' : ‖A'‖ ≤ x') (hx' : ‖X'‖ ≤ y') (hb' : ‖B'‖ ≤ z') :
    ‖tripleRate A X B A' X' B'‖ ≤ (x'*y+x*y')*z+x*y*z' :=
  (norm_add_le _ _).trans (add_le_add (mul_bound ((norm_add_le _ _).trans
    (add_le_add (mul_bound ha' hx) (mul_bound ha hx'))) hb) (mul_bound (mul_bound ha hx) hb'))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
