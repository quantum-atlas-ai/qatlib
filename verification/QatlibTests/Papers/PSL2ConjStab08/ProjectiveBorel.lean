/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PSL2ConjStab08.MainResults.ProjectiveBorel
import Qatlib.Papers.PSL2ConjStab08.MainResults.AffineFourier
import Mathlib.Algebra.Field.ZMod

set_option warningAsError true

open MulAction
open Qatlib.Papers.PSL2ConjStab08.MainResults.ProjectiveBorel
open Qatlib.Papers.PSL2ConjStab08.MainResults.AffineFourier

namespace QatlibTests.Papers.PSL2ConjStab08

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The central quotient action distinguishes point stabilizers on the projective line over `𝔽₅`. -/
example :
    Function.Injective fun p : Line (ZMod 5) =>
      stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) p ⊓
        stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5))
          (infinity : Line (ZMod 5)) :=
  (borel_restrictions_of_card (F := ZMod 5) (by decide)).2.1

/-- The normalized affine PGL matrix of slope one acts as translation. -/
example : pglUpper (1 : (ZMod 5)ˣ) 1 • affine 0 = affine (1 : ZMod 5) := by
  simpa using pgl_upper_affine (1 : (ZMod 5)ˣ) 1 0

/-- The Fourier readout of an affine state over `𝔽₅` gives mass `1/20` to a specified miss. -/
example (χ : AddChar (ZMod 5) ℂ) (hχ : χ ≠ 0) :
    Complex.normSq (readout χ 0 1) = 1 / 20 := by
  rw [readout_probability χ hχ (by decide)]
  norm_num [ZMod.card]

end QatlibTests.Papers.PSL2ConjStab08
