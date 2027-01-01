/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.MovingContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiability of the actual isolated ordered energy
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


/-- A moving spectral line is an eigenspace on both sides
of the actual Hamiltonian. -/
theorem line_eigen (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s : ℝ) :
    K s * line hk i s = energy hk i s • line hk i s ∧
    line hk i s * K s = energy hk i s • line hk i s := by
  have he : Diagonalizes (K s) (hk s).eigenvectorBasis (fun j => energy hk j s) :=
    hermitian_basis (hk s)
  have h := (he.shift (energy hk i s)).annihilates (i := i) (by simp)
  rw [sub_mul,Matrix.smul_mul,one_mul,mul_sub,Matrix.mul_smul,mul_one] at h
  exact ⟨sub_eq_zero.mp h.1,sub_eq_zero.mp h.2⟩

/-- Multiplication by the overlap of the two lines
eliminates division by an eigenvector component. -/
theorem line_sandwich (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s t : ℝ) :
    line hk i t*(K t-K s)*line hk i s =
      (energy hk i t-energy hk i s) • (line hk i t*line hk i s) := by
  rw [mul_sub,sub_mul,(line_eigen hk i t).2,Matrix.mul_assoc _ (K s),
    (line_eigen hk i s).1,Matrix.smul_mul,Matrix.mul_smul,sub_smul]

/-- Trace identity for the difference quotient of the
ordered energy. It is exact even at a zero increment. -/
theorem energy_slope (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s t : ℝ) :
    trace (line hk i t*slope K s t*line hk i s) =
      slope (energy hk i) s t * trace (line hk i t * line hk i s) := by
  rw [slope_def_module,slope_def_module,Matrix.mul_smul,Matrix.smul_mul,line_sandwich,
    trace_smul,trace_smul,smul_eq_mul,smul_mul_assoc]

/-- The derivative of an ordered energy is the trace of
the perturbation on that line. Only continuity of the
projection is needed in the difference quotient. -/
theorem energy_derivative (hk : ∀ s, (K s).IsHermitian)
    (hc : ContinuousAt (line hk i) s) (hd : HasDerivAt K H s) :
    HasDerivAt (energy hk i) (trace (line hk i s*H*line hk i s)) s := by
  let P := line hk i
  have hp : Tendsto P (𝓝[≠] s) (𝓝 (P s)) := hc.continuousWithinAt
  have ht : Continuous (trace : Matrix (Fin D) (Fin D) ℂ → ℂ) :=
    (traceLinearMap (Fin D) ℂ ℂ).toContinuousLinearMap.continuous
  have hh : trace (P s*P s) = 1 := by
    have he : Projector (P s) := region_projector _ _
    rw [he.2]; exact trace_line _ _ _
  have h₁ : Tendsto (fun t => trace (P t*P s)) (𝓝[≠] s) (𝓝 1) := by
    rw [← hh]
    exact (ht.tendsto _).comp (hp.mul_const _)
  have h₂ : Tendsto (fun t => trace (P t*slope K s t*P s)) (𝓝[≠] s)
      (𝓝 (trace (P s*H*P s))) :=
    (ht.tendsto _).comp ((hp.mul hd.tendsto_slope).mul_const _)
  have h₃ := h₂.div h₁ one_ne_zero
  rw [div_one] at h₃
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine h₃.congr' ?_
  filter_upwards [h₁.eventually (isOpen_ne.mem_nhds one_ne_zero)] with t ht'
  change trace (line hk i t*slope K s t*line hk i s) /
    trace (line hk i t*line hk i s) = _
  rw [energy_slope,mul_div_cancel_right₀ _ ht']

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
