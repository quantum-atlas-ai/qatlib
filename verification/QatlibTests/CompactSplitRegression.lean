/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.LieAlgebraMath.CompactSplit

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.LieAlgebraMath.CompactSplit
open scoped Matrix

example {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (m : InvariantMetric L) :
    IsCompl (LieAlgebra.center ℝ L) (derivedIdeal L) ∧
      LieAlgebra.IsSemisimple ℝ (derivedIdeal L) :=
  ⟨center_is_compl_derived m, derived_is_semisimple m⟩

example (A B C : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ = -A) :
    traceInner ⁅A, B⁆ C = -traceInner B ⁅A, C⁆ := trace_inner_lie_skew A B C hA

example (S : Finset (Matrix (Fin 2) (Fin 2) ℂ)) : Module.finrank ℝ (generatedAlgebra S) ≤ 8 := by
  simpa using generated_finrank_le S
