/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.VerifyShad25.Validity

/-!
# Independent consumer for the shadow-validity reductions

The consumer instantiates the observed record as a list of bits and connects
the promised NO answer to the bound for the finite uniform verifier.
-/

@[expose] public noncomputable section

namespace QatlibTests.VerifyShad25

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.VerifyShad25.Validity

set_option autoImplicit false

/-- The two directions together preserve the full promise for every record type and
matrix dimension. -/
theorem full_promises : ValidityPromise :=
  ⟨validity_both.1, validity_both.2⟩

/-- The supplied binary record is fixed while converting sixteen observable constraints. -/
theorem binary_promises {dim : ℕ} (observable : Fin 16 → Operator dim)
    (recover : List Bool → Fin 16 → ℝ) (sample : List Bool) (alpha beta : ℝ) :
    (ValidShadow observable recover sample alpha ↔ Consistent observable (recover sample) alpha) ∧
    (InvalidShadow observable recover sample beta ↔
      Inconsistent observable (recover sample) beta) :=
  validity_both.1 (List Bool) dim 16 observable recover sample alpha beta

/-- If every state violates a constraint then at most fifteen sixteenths of the uniform
indices pass the probability test, including its prescribed positive slack. -/
theorem sixteen_checks {dim : ℕ} {observable : Fin 16 → Operator dim}
    {recover : List Bool → Fin 16 → ℝ} (sample : List Bool)
    {alpha beta : ℝ} (gap : alpha < beta) (no : InvalidShadow observable recover sample beta)
    (state : DensityOperator dim) :
    let passes := Finset.univ.filter fun index : Fin 16 =>
      |coinBias (traceMean (observable index) state) - coinBias (recover sample index)| ≤
        alpha / 2 + (beta - alpha) / 4
    (passes.card : ℝ) / 16 ≤ 1 - 1 / (16 : ℝ) := by
  exact uniform_sound (by decide) gap ((binary_promises observable recover sample alpha beta).2.mp no) state

/-- A finite two-level measurement uses the actual Born law and the source acceptance map. -/
theorem physical_test (state : DensityOperator 2) (basis : Matrix.unitaryGroup (Fin 2) ℂ)
    (eigenvalue : Fin 2 → ℝ) :
    (spectralLaw state basis).expect (fun b => coinBias (eigenvalue b)) =
      coinBias (traceMean
        (basis.val * Matrix.diagonal (fun b => (eigenvalue b : ℂ)) * basis.valᴴ) state) :=
  spectral_coin state basis eigenvalue

end QatlibTests.VerifyShad25
