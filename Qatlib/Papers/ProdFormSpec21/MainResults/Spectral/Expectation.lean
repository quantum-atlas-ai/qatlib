/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The projector-distance inequality for every supported density matrix
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}


/-- Positive trace-one functionals are monotone on matrices. -/
theorem Density.mono (hρ : Density ρ) (h : A ≤ B) :
    trace (ρ*A) ≤ trace (ρ*B) := by
  obtain ⟨S,hs,hr⟩ := hρ.factor
  have he := (tracePositiveLinearMap ι ℂ ℂ).monotone
    (star_left_conjugate_le_conjugate h S)
  change trace (Sᴴ * A * S) ≤ trace (Sᴴ * B * S) at he
  rwa [trace_sandwich hs hr,trace_sandwich hs hr] at he

/-- A weighted Gram matrix has expectation at most the
squared operator norm for every mixed state. -/
theorem Density.norm_bound (hρ : Density ρ) (X : Matrix ι ι ℂ) :
    (trace (ρ*(Xᴴ*X))).re ≤ ‖X‖^2 := by
  have hh := hρ.mono (CStarAlgebra.star_mul_le_algebraMap_norm_sq X)
  rw [star_eq_conjTranspose,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,mul_one,
    trace_smul,hρ.2] at hh
  simpa only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,mul_one,mul_zero,sub_zero] using (Complex.le_def.mp hh).1

/-- The expectation of a weighted square is real and nonnegative. -/
theorem Density.nonneg (hρ : Density ρ) (X : Matrix ι ι ℂ) :
    0 ≤ trace (ρ*(Xᴴ*X)) := by
  obtain ⟨S,hs,hr⟩ := hρ.factor
  rw [← weighted_gram hs hr]
  exact (posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- On a supported state the loss of a second projection
is exactly the expectation of the squared difference. -/
theorem loss_eq_square (hρ : Density ρ) (hp : Projector P) (hq : Projector Q)
    (h : trace (ρ*P) = 1) :
    1 - trace (ρ*Q) = trace (ρ*((P-Q)ᴴ*(P-Q))) := by
  obtain ⟨ha,hb⟩ := hρ.support hp h
  have he : trace (ρ*(Q*P)) = trace (ρ*Q) := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,ha]
  rw [conjTranspose_sub,hp.1.eq,hq.1.eq,sub_mul,mul_sub P,mul_sub Q,hp.2,hq.2,
    mul_sub ρ,mul_sub ρ,mul_sub ρ,trace_sub,trace_sub,trace_sub,h,he,
    ← Matrix.mul_assoc,hb]
  abel

/-- The lower inequality of (46), without an auxiliary rank
or closeness hypothesis, for all supported density matrices. -/
theorem loss_le (hρ : Density ρ) (hp : Projector P) (hq : Projector Q)
    (h : trace (ρ*P) = 1) :
    1 - (trace (ρ*Q)).re ≤ ‖P-Q‖^2 := by
  have hl := hρ.norm_bound (P-Q)
  rwa [← loss_eq_square hρ hp hq h,Complex.sub_re,Complex.one_re] at hl

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
