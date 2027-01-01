/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Polynomial
public import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.DiamondStabilization

@[expose] public section

/-!
# The violating test in the source's reference dimension

The finite diamond norm is attained on a reference the size of the
input. Rescaling the witness to trace norm one gives the normalization
of Eqs. (30)–(31).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

open Filter

/-- A strict violation in full diamond norm yields an input of norm one
in the exact reference dimension specified by the paper. -/
theorem normalized_test {D : ℕ} {T : Module.End ℂ (Operator D)} {ε : ℝ} (he : 0 ≤ ε)
    (h : ¬ finiteDiamondNorm T ≤ ENNReal.ofReal ε) :
    ∃ X : Joint D D, X.traceNorm = 1 ∧ ε < (tensorLeft T X).traceNorm := by
  obtain ⟨X,hx,h₁⟩ := (diamond_finite_attained_maximum D D T).2
  have hu : ε < (tensorLeft T X).traceNorm := by
    by_contra! hb
    exact h (h₁.le.trans (ENNReal.ofReal_le_ofReal hb))
  have hp : 0 < X.traceNorm := by
    refine lt_of_le_of_ne (Matrix.traceNorm_nonneg _) (fun h₀ => ?_)
    have hz := (Matrix.traceNorm_zero_iff X).mp h₀.symm
    rw [hz,← extend_apply,map_zero,Matrix.traceNorm_zero] at hu
    exact not_lt_of_ge he hu
  refine ⟨((X.traceNorm:ℂ)⁻¹ • X),?_,?_⟩
  · rw [Matrix.traceNorm_smul,norm_inv,Complex.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']
  · rw [diamond_tensorLeft_input_smul,Matrix.traceNorm_smul,norm_inv,
      Complex.norm_of_nonneg hp.le,inv_mul_eq_div,lt_div_iff₀ hp]
    exact (mul_le_of_le_one_right he hx).trans_lt hu

/-- Failure of Eq. (8) on systems with polynomially many Pauli jumps,
tested with the original reference dimension and the original unit sphere. -/
theorem source_obstruction {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, 2^(2*k) ≤ width k ^ 2 ∧
      ∃ f : Table (2*k), (input (paddedFamily f)).scale = 1 ∧
        ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Padded k) A g),
          (g : ℝ) ≤ C*paddedPrinted k →
          ∃ X : Joint (dim (Padded k)) (dim (Padded k)),
            X.traceNorm = 1 ∧ accuracy (2*k) <
              (tensorLeft ((realize u).map - paddedTarget f) X).traceNorm := by
  filter_upwards [polynomial_obstruction hc] with k hk
  obtain ⟨h₁,f,h₂,h⟩ := hk
  refine ⟨h₁,f,h₂,?_⟩
  intro A _ _ g u hg
  exact normalized_test (accuracy_pos _).le (h A g u hg)

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
