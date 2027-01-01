/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restricting the transition norm to the occupied subspace
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- Both sides of an expectation can be projected onto
the occupied input region without changing the trace. -/
theorem Density.compress (hρ : Density ρ) (hp : Projector P)
    (h : trace (ρ*P) = 1) (A : Matrix ι ι ℂ) :
    trace (ρ*(P*A*P)) = trace (ρ*A) := by
  obtain ⟨ha,hb⟩ := hρ.support hp h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hb,trace_mul_cycle,ha]

/-- Projecting an operator onto the input support before
forming the square gives a restricted-norm bound. -/
theorem Density.restricted (hρ : Density ρ) (hp : Projector P)
    (h : trace (ρ*P) = 1) (A : Matrix ι ι ℂ) :
    (trace (ρ*(Aᴴ*A))).re ≤ ‖A*P‖^2 := by
  have he : (A*P)ᴴ*(A*P) = P*(Aᴴ*A)*P := by
    rw [conjTranspose_mul,hp.1.eq]
    simp only [Matrix.mul_assoc]
  have hx := hρ.norm_bound (A*P)
  rwa [he,hρ.compress hp h] at hx

/-- The physical leakage is the weighted square of the
transition from the input to the complementary region. -/
theorem transition_trace (hρ : Density ρ) (hp : Projector P)
    (hv : V ∈ unitaryGroup ι ℂ) :
    1 - trace (V*ρ*Vᴴ*P) = trace (ρ*(((1-P)*V)ᴴ*((1-P)*V))) := by
  have he : ((1-P)*V)ᴴ*((1-P)*V) = 1 - Vᴴ*P*V := by
    have hu : Vᴴ*V = 1 := mem_unitaryGroup_iff'.mp hv
    rw [conjTranspose_mul,hp.complement.1.eq,Matrix.mul_assoc,← Matrix.mul_assoc (1-P),
      hp.complement.2,← Matrix.mul_assoc,mul_sub,mul_one,sub_mul,hu]
  rw [he,mul_sub,mul_one,trace_sub,hρ.2,
    Matrix.mul_assoc V ρ,Matrix.mul_assoc V,trace_mul_comm V]
  simp only [Matrix.mul_assoc]

/-- A bound on the off-diagonal block controls the mixed
leakage without a separate effective spectrum hypothesis. -/
theorem transition_bound (hρ : Density ρ) (hp : Projector P)
    (h : trace (ρ*P) = 1) (hv : V ∈ unitaryGroup ι ℂ) :
    1 - (trace (V*ρ*Vᴴ*P)).re ≤ ‖(1-P)*V*P‖^2 := by
  have hh := hρ.restricted hp h ((1-P)*V)
  rwa [← transition_trace hρ hp hv,Complex.sub_re,Complex.one_re] at hh

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
