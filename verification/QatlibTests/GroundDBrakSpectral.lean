/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.SpectralFidelity
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Ground-state witness in the two-level system

These consumers exercise the measured energy and the exact eigenvector
probability exported by the source proof.
-/

namespace QatlibTests.GroundDBrakSpectral

open Qatlib.Papers.GroundDBrak24.MainResults.SpectralFidelity
open scoped InnerProductSpace

/-- The paper's half-fidelity criterion applied to a complex two-level Hamiltonian. -/
theorem midpoint_ground (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1)
    (hgap : hH.eigenvalues 1 < hH.eigenvalues 0)
    (hmid : energy H ψ ≤ (hH.eigenvalues 1 + hH.eigenvalues 0) / 2) :
    1 / 2 ≤ ‖⟪hH.eigenvectorBasis 1, ψ⟫_ℂ‖ ^ 2 := by
  apply fidelity_ge_half hH ψ hψ 1 (hH.eigenvalues 0) hgap _ hmid
  intro i hi
  fin_cases i
  · exact le_rfl
  · contradiction

end QatlibTests.GroundDBrakSpectral
