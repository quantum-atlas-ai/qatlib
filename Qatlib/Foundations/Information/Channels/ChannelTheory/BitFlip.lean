/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Single-qubit bit-flip mixture

The first coefficient is the probability of applying the identity. The
matrix formula is defined for any real parameter. The probabilistic
interpretation assumes a parameter in the closed unit interval.

The declaration namespace stays fixed for existing users of this map.
-/

@[expose] public section

open scoped Matrix

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger

/-- Pauli X exchanges the two computational basis vectors. -/
def flipGate : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Mix identity and Pauli X conjugation with identity weight noFlip. -/
def bitFlip (noFlip : ℝ) (state : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (noFlip : ℂ) • state + ((1 - noFlip : ℝ) : ℂ) • (flipGate * state * flipGateᴴ)

end Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger
