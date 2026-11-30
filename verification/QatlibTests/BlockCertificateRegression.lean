/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.FormHelpers.BlockComparisonCertificate
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for the Block Comparison Certificate

Consumes the block comparison certificate: the spectral-gap form compresses under any isometry, the Schur-complement condition implies the full block-form inequality, and a two-by-two fixture shows that positivity of both diagonal blocks does not survive cross terms.
-/
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.BlockCertificateRegression
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate Matrix
open scoped BigOperators ComplexOrder
example (c : ℝ) (M G : Matrix (Fin 4) (Fin 4) ℂ) (U : Matrix (Fin 4) (Fin 2) ℂ)
    (h : (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate.gap c M G).PosSemidef) :
    (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate.gap c (Uᴴ*M*U) (Uᴴ*G*U)).PosSemidef := Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate.compress c M G U h
example (c : ℝ) (M0 G0 : Matrix (Fin 2) (Fin 2) ℂ)
    (M1 G1 : Matrix (Fin 3) (Fin 3) ℂ) (B C : Matrix (Fin 2) (Fin 3) ℂ)
    (hD : (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate.gap c M1 G1).PosDef) [Invertible (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate.gap c M1 G1)]
    (hS : (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate.gap c M0 G0-((c:ℂ) • B-C)*(Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate.gap c M1 G1)⁻¹*(((c:ℂ) • B-C)ᴴ)).PosSemidef)
    (v : Fin 2 ⊕ Fin 3 → ℂ) :
    (star v ⬝ᵥ (fromBlocks G0 C Cᴴ G1 *ᵥ v)).re≤
      c*(star v ⬝ᵥ (fromBlocks M0 B Bᴴ M1 *ᵥ v)).re :=
  Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockComparisonCertificate.full_form_bound c M0 G0 M1 G1 B C hD hS v

-- Both diagonal one-dimensional compressions are positive, but cross terms can spoil positivity.
example : ¬(!![(1:ℂ),2;2,1] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  intro h
  have hv := h.dotProduct_mulVec_nonneg (![1,-1] : Fin 2 → ℂ)
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hv
end QatlibTests.BlockCertificateRegression
