/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ErgotropicGap16.MainResults.DegeneratePassivity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ErgotropicGap16.MainResults Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

namespace QatlibTests.DegenerateErgotropy

/-- The fixed physical state has the same zero work maximum under globals and local products. -/
theorem entangled_zero_gap :
    ¬ IsSeparable state ∧
    IsGreatest {w : ℝ | ∃ U ∈ Matrix.unitaryGroup TwoQubit ℂ,
      w = energy totalH state - energy totalH (rotate U state)} 0 ∧
    IsGreatest {w : ℝ | ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ),
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      w = energy totalH state - energy totalH (rotate (U ⊗ₖ V) state)} 0 :=
  ⟨state_entangled, zero_ergotropy⟩

/-- The independently imported partial transpose witness has the exact negative determinant. -/
theorem principal_transpose_witness :
    ((partialTransposeRef state).submatrix (fun i : Fin 2 => (i, i))
      (fun i : Fin 2 => (i, i))).det = (-1 / 16 : ℂ) :=
  partial_transpose_minor

end QatlibTests.DegenerateErgotropy
