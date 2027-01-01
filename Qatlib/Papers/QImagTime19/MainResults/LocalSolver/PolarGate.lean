/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalFilter

@[expose] public section

/-!
# A local unitary from two local matrices

For a local input matrix `ρ` and local filter `F`, take a full singular
value decomposition `ρ Fᴴ = V Σ Wᴴ` and return `W Vᴴ`. Every such
factorization gives the same optimal value, including at rank deficiency.
The mathematical function `gate` fixes one decomposition for each input.
It has no access to the environment, a purification, or the desired
output vector. This exact matrix optimization is separate from the
first-order generator fit discussed near Eq. (35) of arXiv:1901.07653v3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder

variable {D : Type*} [Fintype D] [eqD : DecidableEq D]

private theorem norm_left {U : Matrix D D ℂ} (hu : U ∈ Matrix.unitaryGroup D ℂ)
    (X : Matrix D D ℂ) : (U * X).traceNorm = X.traceNorm := by
  revert hu
  rw [show eqD = (fun a b => Classical.propDecidable (a = b) : DecidableEq D) from
    Subsingleton.elim _ _]
  let _ : DecidableEq D := fun a b => Classical.propDecidable (a = b)
  exact fun h => Matrix.traceNorm_isometry_left ((Matrix.mem_unitaryGroup_iff_isometry _).mp h).1

private theorem norm_right {U : Matrix D D ℂ} (hu : U ∈ Matrix.unitaryGroup D ℂ)
    (X : Matrix D D ℂ) : (X * Uᴴ).traceNorm = X.traceNorm := by
  revert hu
  rw [show eqD = (fun a b => Classical.propDecidable (a = b) : DecidableEq D) from
    Subsingleton.elim _ _]
  let _ : DecidableEq D := fun a b => Classical.propDecidable (a = b)
  exact fun h => Matrix.traceNorm_isometry_right ((Matrix.mem_unitaryGroup_iff_isometry _).mp h).1

/-- Cross matrix on the chosen domain for the normalized QITE objective.
The positive normalizing factor is independent of the candidate gate. -/
def cross (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) :=
  ρ * (filterOp H τ)ᴴ

/-- Local unitary with the inverse polar orientation. Zero singular
values do not require division. The singular vectors are selected by
classical choice, so this is an exact, noncomputable rule. -/
def gate (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) : Matrix.unitaryGroup D ℂ :=
  let h := Matrix.exists_svd_sqrt_eigenvalues (cross H τ ρ)
  h.choose_spec.choose * star h.choose

/-- The real part of the unnormalized input-output overlap. -/
def score (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ)
    (U : Matrix.unitaryGroup D ℂ) : ℝ :=
  (U.val * cross H τ ρ).trace.re

/-- Any full SVD supplies an optimizer by multiplying the right
singular basis by the adjoint of the left one. -/
theorem score_of_svd {H ρ : Matrix D D ℂ} {τ : ℝ}
    (V W : Matrix.unitaryGroup D ℂ) {d : D → ℝ} (hd : ∀ i, 0 ≤ d i)
    (h : cross H τ ρ = V.val * diagonal (fun i => (d i:ℂ)) * W.valᴴ) :
    score H τ ρ (W * star V) = (cross H τ ρ).traceNorm := by
  let A := diagonal (fun i => (d i : ℂ))
  have hp : A.PosSemidef := Matrix.PosSemidef.diagonal fun i => by
    simp [Complex.nonneg_iff, hd i]
  have hv := ((Matrix.mem_unitaryGroup_iff_isometry V.val).mp V.property).1
  have hw := ((Matrix.mem_unitaryGroup_iff_isometry W.val).mp W.property).1
  have hV : V.valᴴ * V.val = 1 := hv
  have hW : W.valᴴ * W.val = 1 := hw
  rw [score, h, norm_right W.property, norm_left V.property]
  change (W.val * V.valᴴ * (V.val * A * W.valᴴ)).trace.re = A.traceNorm
  have he : W.val * V.valᴴ * (V.val * A * W.valᴴ) = W.val * A * W.valᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.valᴴ, ← Matrix.mul_assoc V.valᴴ, hV,
      Matrix.one_mul, Matrix.mul_assoc]
  rw [he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  exact (congrArg Complex.re hp.traceNorm_eq_trace).symm

/-- The chosen gate attains the trace norm, even for an estimated
input matrix which is not a density operator. -/
theorem gate_score (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) :
    score H τ ρ (gate H τ ρ) = (cross H τ ρ).traceNorm := by
  let h := Matrix.exists_svd_sqrt_eigenvalues (cross H τ ρ)
  exact score_of_svd h.choose h.choose_spec.choose (fun _ => Real.sqrt_nonneg _)
    h.choose_spec.choose_spec

/-- Optimality against every competing unitary on the same register. -/
theorem score_le (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ)
    (U : Matrix.unitaryGroup D ℂ) : score H τ ρ U ≤ score H τ ρ (gate H τ ρ) := by
  rw [gate_score, score]
  exact (Complex.re_le_norm _).trans
    ((Matrix.abs_trace_le_traceNorm _).trans_eq (norm_left U.property _))

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
