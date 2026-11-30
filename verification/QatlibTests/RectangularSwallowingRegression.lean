/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TensorNetwork08.MainResults.RectangularSwallowing

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.TensorNetwork08.MainResults
open scoped Matrix.Norms.L2Operator

example (A : Matrix (Fin 2) (Fin 1) ℂ) : ‖squareWorkspace A‖ = ‖A‖ :=
  norm_squareWorkspace A

example (A : Matrix (Fin 1) (Fin 2) ℂ) (ψ : Fin 2 ⊕ Fin 1 → ℂ) :
    squareWorkspace A *ᵥ ψ = Sum.elim (0 : Fin 2 → ℂ) (A *ᵥ (ψ ∘ Sum.inl)) :=
  squareWorkspace_mulVec A ψ

example (A : (i : ℕ) → Matrix (Fin (i + 2)) (Fin (i + 1)) ℂ)
    (hA : ∀ k < 1, A k ≠ 0) :
    (preparePrefix (W := fun i => Fin (i + 1)) A (FlaggedState.basis 0) 1 hA).retained 1 =
      contractedPrefix (W := fun i => Fin (i + 1)) A (Ket 0) 1 1 /
        (prefixScale (W := fun i => Fin (i + 1)) A 1 : ℂ) :=
  prepared_contraction_amplitude (W := fun i => Fin (i + 1)) A 0 1 1 hA
