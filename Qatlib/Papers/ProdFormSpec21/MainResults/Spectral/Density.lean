/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.SourceTheorem1
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Density support from the probability-one condition in Theorem 1
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}


/-- A finite mixed state in the normalization used in Theorem 1. -/
def Density (ρ : Matrix ι ι ℂ) := ρ.PosSemidef ∧ ρ.trace = 1

/-- Orthogonal projection onto a spectral region. -/
def Projector (P : Matrix ι ι ℂ) := P.IsHermitian ∧ P*P = P

/-- The complementary spectral projector is orthogonal as well. -/
theorem Projector.complement (hp : Projector P) : Projector (1-P) := by
  refine ⟨isHermitian_one.sub hp.1,?_⟩
  rw [sub_mul,one_mul,mul_sub,mul_one,hp.2,sub_self,sub_zero]

/-- Factoring a density matrix by its positive square root
turns weighted expectations into traces of conjugates. -/
theorem Density.factor (hρ : Density ρ) :
    ∃ S : Matrix ι ι ℂ, Sᴴ = S ∧ S*S = ρ := by
  exact ⟨CFC.sqrt ρ,(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1,
    CFC.sqrt_mul_sqrt_self ρ (nonneg_iff_posSemidef.mpr hρ.1)⟩

omit [DecidableEq ι] in
/-- Moving the square root under the cyclic trace. -/
theorem trace_sandwich {S : Matrix ι ι ℂ} (hs : Sᴴ = S) (hr : S*S = ρ)
    (X : Matrix ι ι ℂ) : trace (Sᴴ * X * S) = trace (ρ * X) := by
  rw [hs,trace_mul_cycle S X S,hr]

omit [DecidableEq ι] in
/-- Cyclic trace of a weighted square. -/
theorem weighted_gram {S : Matrix ι ι ℂ} (hs : Sᴴ = S) (hr : S*S = ρ)
    (X : Matrix ι ι ℂ) : trace ((X*S)ᴴ*(X*S)) = trace (ρ*(Xᴴ*X)) := by
  rw [← trace_sandwich hs hr,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A probability-one support hypothesis forces genuine
matrix support, including when the density matrix is singular. -/
theorem Density.support (hρ : Density ρ) (hp : Projector P) (h : trace (ρ*P) = 1) :
    P*ρ = ρ ∧ ρ*P = ρ := by
  obtain ⟨S,hs,hr⟩ := hρ.factor
  have hh := weighted_gram hs hr (1-P)
  rw [hp.complement.1.eq,hp.complement.2,mul_sub,mul_one,trace_sub,hρ.2,h,sub_self] at hh
  have he := trace_conjTranspose_mul_self_eq_zero_iff.mp hh
  rw [sub_mul,one_mul,sub_eq_zero] at he
  have hl : P*ρ = ρ := by rw [← hr,← Matrix.mul_assoc,← he]
  refine ⟨hl,?_⟩
  have ha := congrArg Matrix.conjTranspose hl
  rwa [conjTranspose_mul,hp.1.eq,hρ.1.1.eq] at ha

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
