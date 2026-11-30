/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CommGibbsSamp14.GibbsStructure.MinimalConditionalMatrix

set_option warningAsError true

open scoped ComplexOrder
open Qatlib.Papers.CommGibbsSamp14

example : minimalExpectation (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) 1 = 1 :=
  minimalExpectation_unital Matrix.PosDef.one

example (X : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) :
    (minimalExpectation (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) X).trace = X.trace := by
  simpa only [Matrix.one_mul] using minimalExpectation_consistent Matrix.PosDef.one X
