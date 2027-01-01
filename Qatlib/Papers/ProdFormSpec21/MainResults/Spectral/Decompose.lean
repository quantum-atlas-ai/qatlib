/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Fidelity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized orthogonal direction including zero loss
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open scoped InnerProductSpace
variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
variable {u v w z : E₀} {a : ℂ}

/-- A unit orthogonal direction when the residual is nonzero.
At zero residual, the supplied fallback can be any orthogonal
vector, which also allows a one-dimensional ambient space. -/
def direction (u v w : E₀) :=
  if ‖remainder u v‖ = 0 then w
  else (‖remainder u v‖:ℂ)⁻¹ • remainder u v

/-- The chosen direction has zero overlap with the target. -/
theorem direction_orthogonal (hu : ‖u‖ = 1) (hw : ⟪u,w⟫_ℂ = 0) (v : E₀) :
    ⟪u,direction u v w⟫_ℂ = 0 := by
  have ho : ⟪u,remainder u v⟫_ℂ = 0 := (orthogonal_residual_decomposition u v hu).1
  rw [direction]
  split
  · exact hw
  rw [inner_smul_right,ho,mul_zero]

/-- A unit fallback gives a unit direction in all cases. -/
theorem direction_norm (hw : ‖w‖ = 1) (u v : E₀) :
    ‖direction u v w‖ = 1 := by
  rw [direction]
  split
  · exact hw
  next h =>
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ h]

/-- Multiplying the chosen direction by the residual length
recovers the full orthogonal remainder, even at zero length. -/
theorem direction_exact (u v w : E₀) :
    (‖remainder u v‖:ℂ) • direction u v w = remainder u v := by
  rw [direction]
  split
  next h =>
    rw [h,Complex.ofReal_zero,zero_smul]
    exact (norm_eq_zero.mp h).symm
  next h =>
    rw [← mul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),one_smul]

/-- The actual overlap determines both coefficients in the
paper's phase and fidelity decomposition. -/
theorem decompose (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (w : E₀) :
    let f := 1 - ‖⟪u,v⟫_ℂ‖^2
    let θ := Complex.arg ⟪u,v⟫_ℂ
    v = (Real.sqrt (1-f):ℂ) • (phase θ • u) +
      (Real.sqrt f:ℂ) • direction u v w := by
  dsimp only
  rw [← mul_smul,← polar,fidelity_identity hu hv,Real.sqrt_sq (norm_nonneg _),
    direction_exact,remainder]
  abel

/-- The nonzero-loss branch always has a unit direction,
without any assumption on dimension or the fallback vector. -/
theorem positive_direction (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hf : 0 < 1 - ‖⟪u,v⟫_ℂ‖^2) (w : E₀) : ‖direction u v w‖ = 1 := by
  rw [fidelity_identity hu hv] at hf
  have hn : ‖remainder u v‖ ≠ 0 := by intro h;rw [h] at hf;norm_num at hf
  rw [direction,ite_eq_right hn,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
